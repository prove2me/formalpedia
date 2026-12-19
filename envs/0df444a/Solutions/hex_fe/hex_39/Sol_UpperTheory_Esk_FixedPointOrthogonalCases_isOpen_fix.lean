-- Prove2me | solution 1 for UpperTheory.Esk.FixedPointOrthogonalCases.isOpen_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T18:22:28.30756+00:00
-- url     : https://prove2.me/submissions/25be9d11-5b78-4af7-a84c-d31db55b163c

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_f4.hex_44.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Qminor
import Definitions.hex_aa.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicTailEstimateProof
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_31.hex_2b.Thm_UpperTheory_V_Sd_Wc_kcTop
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FixedPointOrthogonalCases
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.Esk.FixedPointOrthogonalCases
theorem _root_.solution (c : Pl F → ℕ) (hc : {w | c w ≠ 0}.Finite) (ψ : TR.Sm F 2)
    (h : ∀ u ∈ Kc c, TR.finRep F 2 u ψ = ψ) : IsOpen {u | TR.finRep F 2 u ψ = ψ} := by
  let S : Subgroup (GF F) :=
    { carrier := {u | TR.finRep F 2 u ψ = ψ}
      one_mem' := by
        show TR.finRep F 2 1 ψ = ψ
        rw [map_one, Module.End.one_apply]
      mul_mem' := fun {a b} ha hb => by
        have ha' : TR.finRep F 2 a ψ = ψ := ha
        have hb' : TR.finRep F 2 b ψ = ψ := hb
        show TR.finRep F 2 (a * b) ψ = ψ
        rw [map_mul, Module.End.mul_apply, hb', ha']
      inv_mem' := fun {a} ha => by
        have ha' : TR.finRep F 2 a ψ = ψ := ha
        show TR.finRep F 2 a⁻¹ ψ = ψ
        calc TR.finRep F 2 a⁻¹ ψ = TR.finRep F 2 a⁻¹ (TR.finRep F 2 a ψ) := by rw [ha']
          _ = ψ := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  exact Subgroup.isOpen_mono (H₁ := Kc c) (H₂ := S) h ((UpperTheory.V.Sd.Wc.kcTop F).1 c hc).1
end UpperTheory.Esk.FixedPointOrthogonalCases
