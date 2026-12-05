-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.fv_te_laws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:59:33.533496+00:00
-- url     : https://prove2.me/submissions/bd8efb45-d3a0-48e2-9c6a-63beeb445afa

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Theorems.hex_25.hex_5e.Thm_GlobalTheory_Mem_Col2_TDat_fv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
theorem solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
    {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T →
    (∀ P c (x : A.N c.1 (S.rep c)), A.fv P c (Submodule.Quotient.mk x) = A.f c.1 (S.rep c) P x) ∧
    (∀ P c, A.fv P c ≠ 0) ∧ ∀ P c, A.te T P c ≠ 0 := by
  intro E K _ _ _ _ n S ST A T _ h
  refine ⟨A.fv_mk h, ?_, ?_⟩
  · intro P c h0
    obtain ⟨x, hx, hn⟩ := h.f_ne c.1 (S.rep c) P
    have eqn := A.fv_mk h P c ⟨x, hx⟩
    rw [h0] at eqn
    exact hn eqn.symm
  · intro P c
    have hx : ∃ t : A.dnN c.1 (S.rep c) P, ∃ e ∈ A.N c.1 (S.rep c), A.f c.1 (S.rep c) P e = 1 ∧
        (t : Fin n → E) = (T : 𝓞 E) • e := by
      obtain ⟨v, hv, hn⟩ := h.f_ne c.1 (S.rep c) P
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (A.f c.1 (S.rep c) P v)⁻¹
      have h1 : A.f c.1 (S.rep c) P (a • v) = 1 := by
        rw [h.f_smul _ _ P a v hv, ha]
        exact inv_mul_cancel₀ hn
      have he := (A.N c.1 (S.rep c)).smul_mem a hv
      exact ⟨⟨_, (h.te_mem _ _ P _ he h1).1⟩, a • v, he, h1, rfl⟩
    unfold TDat.te
    rw [dif_pos hx]
    obtain ⟨e, he, h1, ht⟩ := hx.choose_spec
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    apply (h.te_mem _ _ P e he h1).2
    rw [← ht]
    have hm := Submodule.mem_map_of_mem (f := (A.dnN c.1 (S.rep c) P).subtype) h0
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hm
    exact hm
