-- Prove2me | solution 1 for GlobalTheory.ShareOn.Alg.finrank_eq_of_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:28:28.050341+00:00
-- url     : https://prove2.me/submissions/5d717739-ea98-4daa-b510-ba4c058f8634

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeightsStatement
import Definitions.hex_bb.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainEigenspaceShareStatement
import Definitions.hex_99.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCuspFormsFiniteRegularRepresentationStatement
import Definitions.hex_71.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCharacterPairStatement
import Definitions.hex_66.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShareSizeBoundsAlongFamilyStatement
import Definitions.hex_e8.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamilyStatement
import Definitions.hex_53.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfSemilinear
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Module
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.Alg
theorem _root_.solution {LL W : Type} [Field LL] [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (σ : LL →+* ℂ) (f : (Fin n → LL) →ₛₗ[σ] W) (hli : LinearIndependent ℂ fun k => f (Pi.single k 1))
    (hsp : Submodule.span ℂ (Set.range f) = ⊤) : finrank ℂ W = n := by
  have htop : Submodule.span ℂ (Set.range fun k => f (Pi.single k 1)) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hv : v = ∑ k, v k • Pi.single k (1 : LL) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have := finrank_span_eq_card hli
  rw [htop, finrank_top] at this
  simpa using this
