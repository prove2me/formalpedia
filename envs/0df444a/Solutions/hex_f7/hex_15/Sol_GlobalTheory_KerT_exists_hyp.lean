-- Prove2me | solution 1 for GlobalTheory.KerT.exists_hyp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:59:37.784095+00:00
-- url     : https://prove2.me/submissions/7413e6a9-29e4-4c7d-b2d3-ea2a0fbfa58a

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_fa.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValPowClassNumber
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JetsAllOfColIn
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Theorems.hex_e7.hex_8c.Thm_Formalism_L2_Host_IsEtaT_sq_chiPsi
import Theorems.hex_63.hex_0d.Thm_GlobalTheory_CharValCompare_exists_isSel
import Theorems.hex_21.hex_a0.Thm_GlobalTheory_KerT_exists_cst_one
import Theorems.hex_0a.hex_20.Thm_GlobalTheory_Mem_Base_fields_embC
import Theorems.hex_3a.hex_6a.Thm_GlobalTheory_Mem_ChiIdeal_isChi_chiId
import Theorems.hex_14.hex_c2.Thm_GlobalTheory_Mem_ChiVal_chiId_mem
import Theorems.hex_36.hex_83.Thm_GlobalTheory_Mem_ChiVal_val_sq_eq
import Theorems.hex_06.hex_17.Thm_GlobalTheory_Mem_Col2_AmbIn_ok_iff
import Theorems.hex_0e.hex_87.Thm_GlobalTheory_Mem_Col2_exists_ambIn_ok
import Theorems.hex_3a.hex_29.Thm_GlobalTheory_Mem_Col2_seamOf_ok
import Theorems.hex_8c.hex_72.Thm_GlobalTheory_Mem_DatHecke_exists_base_dat_ok
import Theorems.hex_2e.hex_c9.Thm_GlobalTheory_Mem_StagesInhab_exists_pre_hasLetters
import Theorems.hex_53.hex_53.Thm_GlobalTheory_Mem_StagesInhab_exists_stages_over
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory GlobalTheory.KerT
open GlobalTheory.Mem GlobalTheory.Mem.Col2
theorem solution : ∃ (Z : Dat) (H : D7) (s : Seam H Z.X) (δ : ℂ) (χ : TaylorLogMetric.IdE H → ℂ) (cD : H.what₂.Tau → ℂ)
    (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) (S : Set ℕ)
    (cst : LocCst Z.X (rowSG Z.Pr sel (1 : Tup Z.X.F Z.X.E Z.X.K S))),
    2 ≤ Fintype.card Z.Pr.Word ∧ Nonempty (Formalism.L2.Ker.Base H ⊤ δ) ∧ ∀ u, Hyp Z s ⊤ δ χ cD sel S 1 cst u := by
  classical
  obtain ⟨P, hP, ⟨X⟩, h2⟩ := StagesInhab.exists_pre_hasLetters
  choose r hr using fun k : Fin 2 => IsAlgClosed.exists_pow_nat_eq (P.host.g k : ℂ) (n := 2) (by norm_num)
  let e : Fin 2 → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I / (P.host.g k : ℂ))
  have hg : ∀ k, P.host.g k ≠ 0 := fun k => (P.host.g_prime k).ne_zero
  obtain ⟨B, rfl, Ch, hZ, -, -, hS⟩ := DatHecke.exists_base_dat_ok P X ∅ ∅ (Finset.univ.image r ∪ Finset.univ.image e)
    (by simp) (by simp) (fun z hz => by
      rcases Finset.mem_union.1 hz with h | h <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      · exact IsAlgebraic.of_pow two_pos (by rw [hr]; exact isAlgebraic_nat _)
      · exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero (hg k))
          (by rw [(Complex.isPrimitiveRoot_exp _ (hg k)).pow_eq_one]; exact isAlgebraic_one))
  obtain ⟨⟨B', C, W, V, S, N, G⟩, rfl, -⟩ := StagesInhab.exists_stages_over B hP 1
  obtain ⟨J, hJ⟩ := exists_ambIn_ok B'.host
  obtain ⟨m0, eta, ht⟩ := hZ.hecke
  obtain ⟨sel, hsel⟩ := GlobalTheory.CharValCompare.exists_isSel B'.fields
  have heta : Formalism.L2.Host.IsEtaT B'.host eta :=
    ⟨ht.etaT.unitary, ht.etaT.unr, ht.etaT.res, by
      have h := ht.etaT.inf
      rwa [show B'.fields.embC B'.embLL = Formalism.L2.Host.embPsi B'.host from funext B'.fields_embC] at h⟩
  obtain ⟨cst, hc, htie⟩ := exists_cst_one hZ hsel Set.univ ht
    (fun k => by
      obtain ⟨x, hx⟩ := hS (r k) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      exact ⟨x, B'.embLL.injective (by rw [map_pow, hx, hr, map_natCast])⟩)
    (fun k => hS (e k) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hJ' := (J.ok_iff B' C W V S N G).1 hJ
  refine ⟨B'.dat X Ch, assemble B' C W V S N G, seamOf B' C W V S N G, J.δ, chiId (eta * eta), J.cD, sel, Set.univ, cst, h2,
    ⟨J.toRec B' C W V S N G⟩, fun u => ⟨hZ, ⟨seamOf_ok B' C W V S N G, rfl, ⟨top_ne_bot, by simp⟩, hJ'.1,
      ChiIdeal.isChi_chiId _ _ heta.sq_chiPsi, hJ'.2⟩, fun 𝔞 _ => ?_, hsel, Set.subset_univ _, fun _ _ => Set.mem_univ _, fun _ _ => by simp, hc, m0, eta, ht, htie⟩⟩
  refine ChiVal.chiId_mem (eta * eta) B'.embLL.fieldRange (fun w => ?_) 𝔞
  rw [Formalism.L2.Host.HChar.val_mul, Units.val_mul, ChiVal.val_sq_eq]
  have h3 : eta.valTw (1 / 2) w ∈ B'.embLL.fieldRange := ⟨_, ht.etaVal w⟩
  exact mul_mem (pow_mem h3 2) (natCast_mem _ _)
