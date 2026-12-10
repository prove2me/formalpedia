-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SigL.sig_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:48:24.518482+00:00
-- url     : https://prove2.me/submissions/fdb1b38f-fe91-47c3-a821-544e83f82a96

import Mathlib
import Definitions.hex_de.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetBox
import Definitions.hex_27.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOne
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Theorems.hex_1f.hex_50.Thm_GlobalTheory_CompanionTheory_SigL_mod_sub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e3.hex_58.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_mx
import Theorems.hex_42.hex_5a.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_pair
import Theorems.hex_41.hex_55.Thm_GlobalTheory_CompanionTheory_SigL_abs_finite
import Theorems.hex_f7.hex_22.Thm_GlobalTheory_CompanionTheory_SigL_exists_box
import Theorems.hex_f8.hex_d8.Thm_GlobalTheory_CompanionTheory_SigL_measurableSet_box
import Theorems.hex_0f.hex_c3.Thm_GlobalTheory_CompanionTheory_SigL_measurable_toX
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_10.hex_69.Thm_GroundTheory_Global_IdeleGroup_t2Space
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SigL
variable {D : D7} {a b c r t : ℕ}
namespace GlobalTheory.CompanionTheory.SigL
theorem _root_.solution (S : Finset (Pl D)) {e : AE D} (hS : IsIdem S e) (he : e * e = e)
    [T2Space (XS D a r t e)] [BorelSpace (XS D a r t e)]
    (P : Measure (Mx D a r × Mx D a t)) [IsFiniteMeasureOnCompacts P] :
    IsFiniteMeasureOnCompacts (sig S he P) := by
  obtain ⟨T₁, hT₁, h₁⟩ := exists_box S hS a r
  obtain ⟨T₂, hT₂, h₂⟩ := exists_box S hS a t
  obtain ⟨q1, -, -, w1, -⟩ := top_mx (D := D) a r
  obtain ⟨q2, -, -, w2, -⟩ := top_mx (D := D) a t
  obtain ⟨g1, g2⟩ := top_pair (D := D) a r t
  have oX : OpensMeasurableSpace (XS D a r t e) := BorelSpace.opensMeasurable
  have oM : OpensMeasurableSpace (Mx D a r × Mx D a t) := g1.opensMeasurable
  have c1 : ContinuousAdd (Mx D a r) := q1.toContinuousAdd
  have c2 : ContinuousAdd (Mx D a t) := q2.toContinuousAdd
  have c3 : ContinuousAdd (Mx D a r × Mx D a t) := Prod.continuousAdd
  have t3 : T2Space (Mx D a r × Mx D a t) := Prod.t2Space
  refine abs_finite (toX he) (measurable_toX he) Subtype.val continuous_subtype_val (measurableSet_box S) P
    (T₁ ×ˢ T₂) (hT₁.prod hT₂) (fun z hz => ?_)
  have e1 : z - ((toX he z).1 : Mx D a r × Mx D a t) = ((1 - e) • z.1, (1 - e) • z.2) :=
    Prod.ext (mod_sub e z.1) (mod_sub e z.2)
  rw [e1]
  exact ⟨h₁ _ hz.1, h₂ _ hz.2⟩
end GlobalTheory.CompanionTheory.SigL
