-- Prove2me | Theorems.hex_39.hex_7b.Thm_GlobalTheory_ShFam_AsmCheck_Lw_wtOfN
-- name    : GlobalTheory.ShFam.AsmCheck.Lw_wtOfN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:31.772836+00:00
-- url     : https://prove2.me/theorems/397bf7bb-717c-5aa8-920e-b6d7f4c2ed6f
-- title:
--   Asm Check: Lw wt Of N
-- statement:
--   The Asm Check construction uses the Lw wt Of N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L116-L119

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}
variable {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (L : CmList A) (C : CxSt D.what₂.LL)

theorem GlobalTheory.ShFam.AsmCheck.Lw_wtOfN {i : ℕ} (w : WeightFamilies.Wt D i) (hp : S.Dw.p = (D.R.sigW i).1) (hq : S.Dw.q = (D.R.sigW i).2)
    (Φ : s.Flag) (k : s.Comp) : s.Lw L Φ k (wtOfN N w) = (Φ.C k).LEx (exKey S.Dw (wtA w) w.n) := by sorry
