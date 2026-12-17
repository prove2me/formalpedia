-- Prove2me | Theorems.hex_08.hex_21.Thm_GlobalTheory_CovHt_KeySection_exists_twist
-- name    : GlobalTheory.CovHt.KeySection.exists_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:31:55.461869+00:00
-- url     : https://prove2.me/theorems/082158e5-62e2-5bef-b13f-0b34b86c0a67
-- title:
--   Key Section: exists twist
-- statement:
--   The Key Section construction uses the exists twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarryingSectionOrders.lean#L108-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarryingSectionOrders.lean#L108-L120

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_33.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionWeightBound
import Definitions.hex_e4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyUnitPowTwistingSectionOnComponent
import Definitions.hex_da.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemCuspFormsOfBoundedSectionComponent
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_54.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaBoundLengthUnitStatement
import Definitions.hex_3d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSqThetaConstantSpanningClassesLeExpStatement
import Definitions.hex_51.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameExponentialVolumeSmallStatement
import Definitions.hex_76.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameExponentialVolumeLargeStatement
import Definitions.hex_f1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarryingSectionOrders
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_90.hex_2d.Thm_GlobalTheory_LevelSquare_exists_twist
import Theorems.hex_e8.hex_98.Thm_GlobalTheory_SymFrame_exists_twist
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_69.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTies1_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.KeySection
open GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.ThetaConst GlobalTheory.EtaForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem GlobalTheory.CovHt.KeySection.exists_twist {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x om : ℝ} (h : FlatDegree U x om) (Z : Comp Xo c)
    (hZ : HasPts U Z) (n : ℤ) : ∃ S : ConstSec U x Z (parWt Dw fun _ => -n) 0,
      S.deg = n * (Fintype.card (Psi H) * (((Dw.p : ℝ) - Dw.q) / 2 * om)) := by sorry
