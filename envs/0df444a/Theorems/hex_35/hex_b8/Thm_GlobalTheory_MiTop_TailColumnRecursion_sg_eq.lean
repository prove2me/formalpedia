-- Prove2me | Theorems.hex_35.hex_b8.Thm_GlobalTheory_MiTop_TailColumnRecursion_sg_eq
-- name    : GlobalTheory.MiTop.TailColumnRecursion.sg_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T05:47:31.452744+00:00
-- url     : https://prove2.me/theorems/35b8ad7b-9844-542b-bdc5-91d08cdce9b2
-- title:
--   Tail Column Recursion: sg eq
-- statement:
--   The Tail Column Recursion construction uses the sg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReferenceTupleFamilyPeriodEqPeriod.lean#L197-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ReferenceTupleFamilyPeriodEqPeriod.lean#L197-L208

import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsIntegralPendingObjectSymmetricFormsLevel
import Definitions.hex_8f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodZeroOfClassPeriodDecompositionAl
import Definitions.hex_a3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleFamilyPeriodEqPeriod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bf.hex_9d.Thm_Formalism_L2_Col_RowPar_sg_eq
import Theorems.hex_75.hex_fb.Thm_Formalism_L2_Forms_TwPTiedS_sg_eq
import Theorems.hex_31.hex_ab.Thm_Formalism_L2_Forms_TwPTied_sg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.TailColumnRecursion
open Classical
open Formalism.L2.Forms GlobalTheory.Core.Rk.Top Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev
variable {D : D7}

theorem GlobalTheory.MiTop.TailColumnRecursion.sg_eq {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {Pm : PeriodMap D.R C}
    {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A Pm}
    {bad : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.F))} {K : ClassesAtPrimes M bad} {okW : D.what₂.places.Pl → Prop}
    (V : ValuationAtPrimes K okW) {K0 : ClsPTied u} (V0 : ValPTied u K0) : sgTG M = sgT u := by sorry
