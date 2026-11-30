-- Prove2me | Theorems.hex_04.hex_7e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_mem_subalgebra
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_mem_subalgebra
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:55:40.264313+00:00
-- url     : https://prove2.me/theorems/047e0abb-c966-5483-9b58-2e2b988d9c20
-- title:
--   Witt Frame Localiser Orders: key Matrix mem subalgebra
-- statement:
--   The Witt Frame Localiser Orders construction uses the key Matrix mem subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3038-L3042
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3038-L3042

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_mem_subalgebra {R : Type} {A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (r : ℕ)
    (ts : Fin r → A) (u : A) (T : Matrix (Fin r) (Fin r) A) (b : Fin r → A) (h1 : ∀ i, ts i ∈ S) (h2 : u ∈ S)
    (h3 : ∀ i j, T i j ∈ S) (h4 : ∀ l, b l ∈ S) (i j : Fin (r + 1)) : Formalism.CountingSumsFrames.borderedMatrix r ts u T b i j ∈ S := by sorry
