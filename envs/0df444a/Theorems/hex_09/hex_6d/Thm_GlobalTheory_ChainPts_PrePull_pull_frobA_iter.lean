-- Prove2me | Theorems.hex_09.hex_6d.Thm_GlobalTheory_ChainPts_PrePull_pull_frobA_iter
-- name    : GlobalTheory.ChainPts.PrePull.pull_frobA_iter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:46:39.513764+00:00
-- url     : https://prove2.me/theorems/096dc0df-870d-5dd3-b1bb-f73538f85ea8
-- title:
--   Pre Pull: pull frob A iter
-- statement:
--   The Pre Pull construction uses the pull frob A iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrechainPullback.lean#L111-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrechainPullback.lean#L111-L121

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_05.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftPullback
import Definitions.hex_e5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSubschemeCounitIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_cc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariant
import Definitions.hex_3a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullback
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PrePull
local notation "pb" => Scheme.Modules.pullback
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  {B B' : Vert.Model O} (g : Vert.Model.Hom B' B) {Λ : Type} [CommRing Λ]

theorem GlobalTheory.ChainPts.PrePull.pull_frobA_iter (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) (h' : (p : Γ((fibI p B').subscheme, ⊤)) = 0)
    (M : AM B Λ) [hM : M.V.IsQuasicoherent] (M' : AM B' Λ) (e : M' ≅ (pullA g.f).obj M) (k : ℕ) :
    ((frobA p h)^[k] M).V.IsQuasicoherent ∧
      Nonempty ((frobA p h')^[k] M' ≅ (pullA g.f).obj ((frobA p h)^[k] M)) := by sorry
