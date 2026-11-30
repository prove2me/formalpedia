-- Prove2me | Theorems.hex_07.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_splitOver_self
-- name    : GlobalTheory.CompanionTheory.Ar.TowerOfTest.splitOver_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:53:25.100243+00:00
-- url     : https://prove2.me/theorems/07cdfe79-af83-5f9d-8332-62bd542d8872
-- title:
--   Tower Of Test: split Over self
-- statement:
--   The Tower Of Test construction uses the split Over self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L62-L64

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi

theorem GlobalTheory.CompanionTheory.Ar.TowerOfTest.splitOver_self (F : Type) [Field F] :
    SplitOver (Spec.map (CommRingCat.ofHom (RingHom.id F))) (RingHom.id F) := by sorry
