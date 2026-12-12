-- Prove2me | Theorems.hex_3e.hex_0c.Thm_GlobalTheory_LatJet_An_Check_jet_const
-- name    : GlobalTheory.LatJet.An.Check.jet_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:33:26.800279+00:00
-- url     : https://prove2.me/theorems/3e0ce250-c5be-5948-a68d-9f5b68707895
-- title:
--   Check: jet const
-- statement:
--   The Check construction uses the jet const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/StepsNonvacuous.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/StepsNonvacuous.lean#L144-L147

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_FibreDeriv_jet_const
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_c1.hex_06.Thm_GlobalTheory_TangentOrigin_jet_const
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.PeriodFamily
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD defCoord polydisc)
open scoped Classical Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {𝔠 : FracId (FR E)} {φ : I → E →+* ℂ} {L : Set E} {n : ℕ}
  {T : CxPt 𝔠 φ L} {J : JetRing ℂ I n}
attribute [instance] Germ.cr Germ.alg
open GlobalTheory.LatJet.An.Check
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsLatOf)

theorem GlobalTheory.LatJet.An.Check.jet_const (J : JetRing ℂ I n) (a : ℂ) : jet J (fun _ ↦ a) = algebraMap ℂ J.B a := by sorry
