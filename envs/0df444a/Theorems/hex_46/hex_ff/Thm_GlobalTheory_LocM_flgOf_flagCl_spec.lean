-- Prove2me | Theorems.hex_46.hex_ff.Thm_GlobalTheory_LocM_flgOf_flagCl_spec
-- name    : GlobalTheory.LocM.flgOf_flagCl_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:16:46.98648+00:00
-- url     : https://prove2.me/theorems/46ff8dab-a813-5f52-9518-3891cd4c5054
-- title:
--   Loc M: flg Of flag Cl spec
-- statement:
--   The Loc M construction uses the flg Of flag Cl spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlgOfFlagClSpec.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlgOfFlagClSpec.lean#L12-L31

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_99.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AllStepsHoldOfHasDRStatement
import Definitions.hex_86.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHoldStatement
import Definitions.hex_f7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagClosureStatement
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_f0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlgOfFlagClSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.LocM

theorem GlobalTheory.LocM.flgOf_flagCl_spec : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p) (P : ∀ B : ct.Mdl, Lat B → Prop) (Z : ct.Mdl) (s : (flgOf ct P).FlagData Z), IsFlagCl Z s.1 ((flgOf ct P).flagCl Z s) := by sorry
