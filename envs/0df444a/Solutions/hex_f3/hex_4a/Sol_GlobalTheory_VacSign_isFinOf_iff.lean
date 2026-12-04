-- Prove2me | solution 1 for GlobalTheory.VacSign.isFinOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:55:47.038429+00:00
-- url     : https://prove2.me/submissions/2076bc91-f086-4dfa-905b-0334f69ae946

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Theorems.hex_ae.hex_53.Thm_GlobalTheory_LatVac_infPart_pair
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacSign
open GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.VacSign
theorem _root_.solution (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (u : WO S T) :
    IsFinOf S T γ u ↔ u = finTens 1 γ := by
  constructor
  · rintro ⟨h1, h2⟩
    ext i j
    refine SplitScalar.adele_ext ?_ ?_
    · exact (congrFun (congrFun h1 i) j).trans (infPart_pair _ _).symm
    · exact congrFun (congrFun h2 i) j
  · rintro rfl
    exact ⟨Matrix.ext fun i j => infPart_pair _ _, rfl⟩
end GlobalTheory.VacSign
