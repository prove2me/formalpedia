-- Prove2me | solution 1 for Formalism.L2.SG.Pf.normTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:23:59.564234+00:00
-- url     : https://prove2.me/submissions/f37e6b4d-88f6-43b3-b0bf-5b5de7a42766

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Theorems.hex_0a.hex_b5.Thm_Formalism_L2_SG_Pf_hsNormSq_of_semi
import Theorems.hex_cc.hex_4d.Thm_Formalism_L2_SG_Pf_norm_shT
import Theorems.hex_42.hex_3e.Thm_Formalism_L2_SG_Pf_kmat_eq
import Theorems.hex_bb.hex_fa.Thm_Formalism_L2_SG_PackageTie2_inner_colT
import Theorems.hex_a4.hex_90.Thm_Formalism_L2_SG_PackageTie2_shT_tr
import Theorems.hex_87.hex_b0.Thm_Formalism_L2_SG_PackageTie_K0_eq_K_of_degSet_eq_zero
import Theorems.hex_79.hex_09.Thm_Formalism_L2_SG_PackageTie_norm_hsEmb_sq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (u u' : D.what₂.Word) : NormTie hF u u' := by
  intro hd hd' hE hA hId hK2
  obtain ⟨K, hsum, hK⟩ := hE
  have hKm := kmat_eq hF hd hd' K hK
  have hs : ∀ S : Set (TT Y u u'), Summable (S.indicator (Y.tO u u').op) := fun S =>
    Summable.of_norm_bounded hA.1 fun t => by
      by_cases h : t ∈ S
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  rw [Formalism.L2.SG.PackageTie.K0_eq_K_of_degSet_eq_zero hs hId hK2]
  have hKK : (Y.tO u u').K = Formalism.L2.SG.PackageTie.hsEmb K :=
    (hsum.map (Formalism.L2.SG.PackageTie.hsEmb (Wq := CM (Y.cs u')) (Wp := CM (Y.cs u)))
      (LinearMap.continuous_of_finiteDimensional _)).tsum_eq
  rw [hKK, Formalism.L2.SG.PackageTie.norm_hsEmb_sq, hKm]
  have := finiteDimensional_colT (hF.shBij u)
  have := finiteDimensional_colT (hF.shBij u')
  have := FiniteDimensional.complete ℂ (ColT (hF.shInj u))
  exact (hsNormSq_of_semi (tr (hF.shBij u) (hF.shBij u') K) K (shTAdd (hF.shInj u'))
    (fun c x => shT_smul _ c x) (fun x y => (inner_colT _ y x).symm) (hF.shBij u').2
    (shT (hF.shInj u)) norm_shT (fun x => (shT_tr _ _ K x).symm))
end Formalism.L2.SG.Pf
