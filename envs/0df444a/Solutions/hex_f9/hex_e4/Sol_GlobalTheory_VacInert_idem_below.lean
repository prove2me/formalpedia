-- Prove2me | solution 1 for GlobalTheory.VacInert.idem_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:16.33319+00:00
-- url     : https://prove2.me/submissions/3accfbf1-f7dd-4363-9621-951f94ee88dc

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_94.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTildeStatement
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharactersStatement
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctionsStatement
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_75.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramified
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacInert
variable {D : D7}
namespace GlobalTheory.VacInert
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε)
    {a : AF D.host.F} (ha : a * a = a) (hεa : ε * a = a) : a = 0 ∨ a = ε := by
  obtain ⟨α, rfl, h1, h0⟩ := hε
  obtain ⟨a1, a2⟩ := a
  have e1 : a1 = 0 := (congrArg Prod.fst hεa).symm.trans (zero_mul a1)
  have e2 : α * a2 = a2 := congrArg Prod.snd hεa
  have e3 : a2 * a2 = a2 := congrArg Prod.snd ha
  have e4 : ∀ w, w ≠ v → evalV D.host.F w a2 = 0 := fun w hw => by
    rw [← e2, map_mul, h0 w hw, zero_mul]
  have e5 := congrArg (evalV D.host.F v) e3
  rw [map_mul] at e5
  have ext : ∀ a b : Af D.host.F, (∀ w, evalV D.host.F w a = evalV D.host.F w b) → a = b :=
    fun a b h => Subtype.ext (funext h)
  by_cases h : evalV D.host.F v a2 = 0
  · left
    refine Prod.ext e1 (ext _ _ fun w => ?_)
    by_cases hw : w = v
    · rw [hw]; exact h.trans (map_zero _).symm
    · exact (e4 w hw).trans (map_zero _).symm
  · right
    refine Prod.ext e1 (ext _ _ fun w => ?_)
    by_cases hw : w = v
    · rw [hw]; exact (mul_left_cancel₀ h (e5.trans (mul_one _).symm)).trans h1.symm
    · exact (e4 w hw).trans (h0 w hw).symm
end GlobalTheory.VacInert
