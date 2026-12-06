-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:49:33.256484+00:00
-- url     : https://prove2.me/submissions/fe70e05a-3836-44c9-9292-a2dcb2950c1e

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_83.hex_5c.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_cj_cj
import Theorems.hex_3e.hex_18.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_cj_fix
import Theorems.hex_4a.hex_94.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_exists_coord
import Theorems.hex_64.hex_ef.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_reduced
import Theorems.hex_3b.hex_73.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_trace_dual
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_unram
import Theorems.hex_44.hex_ae.Thm_GlobalTheory_SgGlob_LocModel_continuous_char
import Theorems.hex_be.hex_b7.Thm_GlobalTheory_SgGlob_LocModel_exists_de
import Theorems.hex_a5.hex_2c.Thm_GlobalTheory_SgGlob_LocModel_exists_haar
import Theorems.hex_5d.hex_61.Thm_GlobalTheory_SgGlob_LocModel_exists_haar_split
import Theorems.hex_d3.hex_a6.Thm_GlobalTheory_SgGlob_LocModel_exists_splitG
import Theorems.hex_2a.hex_37.Thm_GlobalTheory_SgGlob_LocModel_int_algebraMap
import Theorems.hex_18.hex_cd.Thm_GlobalTheory_SgGlob_LocModel_isOpen_coord
import Theorems.hex_93.hex_1d.Thm_GlobalTheory_SgGlob_LocModel_psiE_eq_one_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
theorem solution {θ : A.Ep} {t n : A.Fp} (h : IsUnitGen A.cj θ t n) :
    ∃ (M : Model A.Fp A.Ep) (de : A.Fp), M.OK ∧ de ≠ 0 ∧
      (∀ x : A.Fp, (haveI := A.ellPrime;
        ∀ y ∈ 𝒪[A.Fp], ‖Algebra.trace ℚ_[resChar p] A.Fp (x * y)‖ ≤ 1) ↔ de * x ∈ 𝒪[A.Fp]) ∧
      M.L.cj = A.cj ∧ (∀ y, M.L.psi0 y = A.psiE (-(algebraMap A.Fp A.Ep de⁻¹ * y))) ∧
      (M.split.isSome ↔ A.split.isSome) ∧
      ∀ G : SplitG M.L, M.split = some G →
        (G.q : A.Fp) = (resChar p : A.Fp) ∧ ∃ S, A.split = some S ∧ S.e = G.e := by
  haveI := A.ellPrime
  haveI := A.lf
  haveI := A.char0
  haveI := A.top
  haveI := A.borel
  haveI := A.qlFin
  haveI : IsTopologicalAddGroup A.Ep := IsModuleTopology.topologicalAddGroup A.Fp A.Ep
  obtain ⟨de, hde, hgen⟩ := exists_de (K := A.Fp) (resChar p) A.qlCont
  let ψ : AddChar A.Ep ℂ :=
    A.psiE.compAddMonoidHom (-(AddMonoidHom.mulLeft (algebraMap A.Fp A.Ep de⁻¹)))
  have hψ : ∀ y, ψ y = A.psiE (-(algebraMap A.Fp A.Ep de⁻¹ * y)) := fun _ => rfl
  have hψ1 : ∀ y, ψ y = 1 ↔ ‖Algebra.trace ℚ_[resChar p] A.Fp (de⁻¹ * Algebra.trace A.Fp A.Ep y)‖ ≤ 1 := by
    intro y
    rw [hψ, psiE_eq_one_iff, map_neg, map_neg, norm_neg, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hdual : ∀ x : A.Ep, (∀ y ∈ A.O, ψ (x * y) = 1) ↔ x ∈ A.O := by
    intro x
    rw [A.O_def, ← h.trace_dual A.rank]
    constructor
    · intro hx y hy
      have := (hgen (de⁻¹ * Algebra.trace A.Fp A.Ep (x * y))).1 fun c hc => by
        have h2 := (hψ1 _).1 (hx (algebraMap A.Fp A.Ep c * y) ((A.O_def _).2 ((int_algebraMap hc).mul hy)))
        rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul] at h2
        convert h2 using 3
        ring
      rwa [mul_inv_cancel_left₀ hde] at this
    · intro hx y hy
      rw [hψ1]
      have := (hgen (de⁻¹ * Algebra.trace A.Fp A.Ep (x * y))).2 (by
        rw [mul_inv_cancel_left₀ hde]; exact hx y ((A.O_def y).1 hy)) 1 (one_mem _)
      rwa [mul_one] at this
  obtain ⟨f, hf⟩ := h.exists_coord
  have hfO : ∀ x, x ∈ (A.O : Set A.Ep) ↔ (f x).1 ∈ 𝒪[A.Fp] ∧ (f x).2 ∈ 𝒪[A.Fp] := fun x =>
    (A.O_def x).trans (hf x)
  let L : LocE A.Fp A.Ep :=
    { cj := A.cj
      cj_cj := h.cj_cj
      cj_fix := h.cj_fix
      free := A.free
      rank := A.rank
      reduced := h.reduced
      top := A.top
      O := A.O
      O_def := A.O_def
      unram := fun ϖ hϖ x hx => h.unram A.O A.O_def ϖ hϖ.prime x hx
      psi0 := ψ
      local_additive_char_continuous := continuous_char ψ A.O (isOpen_coord f _ hfO) A.O.zero_mem fun x hx => by
        simpa using (hdual x).2 hx 1 A.O.one_mem
      local_additive_char_conj := fun y => by
        have e : A.cj y = y + (A.cj y - y) := by ring
        have : ψ (A.cj y - y) = 1 := by
          rw [hψ1, map_sub, Algebra.trace_eq_of_algEquiv A.cj]; simp
        rw [e, AddChar.map_add_eq_mul, this, mul_one]
      additive_character_dual_ring := hdual }
  cases hS : A.split with
  | none =>
    obtain ⟨μ, h1, h2, h3⟩ := exists_haar f _ hfO
    exact ⟨⟨L, none, μ⟩, de, ⟨A.lf, A.char0, A.borel, h1, h2, h3⟩, hde, hgen, rfl, hψ, by simp,
      fun G hG => by cases hG⟩
  | some S =>
    obtain ⟨G, hG1, hG2⟩ := exists_splitG L S
    obtain ⟨μ, hμ⟩ := exists_haar_split L G
    refine ⟨⟨L, some G, μ⟩, de, ⟨A.lf, A.char0, A.borel, hμ⟩, hde, hgen, rfl, hψ, by simp, fun G' hG' => ?_⟩
    obtain rfl : G = G' := Option.some.inj hG'
    exact ⟨by rw [hG2]; exact S.q_eq, S, rfl, hG1.symm⟩
