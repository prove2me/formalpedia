-- Prove2me | Theorems.hex_0e.hex_3e.Thm_GlobalTheory_CoverDesc_ruleDown_mem
-- name    : GlobalTheory.CoverDesc.ruleDown_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:45:27.454956+00:00
-- url     : https://prove2.me/theorems/0e3e7554-2cb6-5540-8deb-5d12764b029a
-- title:
--   Cover Desc: rule Down mem
-- statement:
--   The Cover Desc construction uses the rule Down mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionConstantOnFibresDescends.lean#L221-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionConstantOnFibresDescends.lean#L221-L241

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_c9.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_EvNatPf
import Definitions.hex_e2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGeometricPointOfFaithfullyFlatFiniteTyStatement
import Definitions.hex_21.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatDescentGeometricPointsStatement
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftFiniteEtaleSurjectionTestRingStatement
import Definitions.hex_9a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleGoodCoverLevelMapStatement
import Definitions.hex_3f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionConstantOnFibresDescends
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.CoverDesc
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (d : DeltaDat Xo c 0) (hpq : 1 ≤ Dw.p + Dw.q) (hl : d.IsLev)
include hpq hl

theorem GlobalTheory.CoverDesc.ruleDown_mem {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {g : Rul d.Xo₂ d.c₂} (hg : g ∈ sec d.Xo₂ d.c₂ a n)
    (hF : GlobalTheory.LevPull.FibConst d g) : ruleDown d g ∈ sec Xo c a n := by sorry
