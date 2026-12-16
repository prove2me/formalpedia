-- Prove2me | Theorems.hex_3b.hex_94.Thm_GlobalTheory_GModMap_quasiCompact_quasiSeparated
-- name    : GlobalTheory.GModMap.quasiCompact_quasiSeparated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:28:10.984219+00:00
-- url     : https://prove2.me/theorems/3b94071c-ca53-524d-b39d-346003d6bcce
-- title:
--   GMod Map: quasi Compact quasi Separated
-- statement:
--   The GMod Map construction uses the quasi Compact quasi Separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuasiCompactQuasiSeparatedOverBase.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuasiCompactQuasiSeparatedOverBase.lean#L10-L17

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuasiCompactQuasiSeparatedOverBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GModMap

theorem GlobalTheory.GModMap.quasiCompact_quasiSeparated : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X), π ≫ X.s = Z.s →
    QuasiCompact π ∧ QuasiSeparated π := by sorry
