-- Prove2me | Theorems.hex_20.hex_51.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_DDsp_7e01339c66f2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mem_DDsp_7e01339c66f2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:02.116472+00:00
-- url     : https://prove2.me/theorems/2051cc6b-1a01-5040-b2a1-a993dafc5b8a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mem DDsp 7e01339c66f2: P2 M Formalism Main Notions Bridge Lemma  mem DDsp 7e01339c66f2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mem DDsp 7e01339c66f2 construction uses the P2 M Formalism Main Notions Bridge Lemma  mem DDsp 7e01339c66f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselBoundFamilyOfDoubleCoset.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselBoundFamilyOfDoubleCoset.lean#L16-L18

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₄
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates

theorem P2M_Formalism_MainNotions_BridgeLemma__mem_DDsp_7e01339c66f2 {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) {g : Mx k r} (hg : g ∈ UH (Hpk k r)) : σ g w0 ∈ DDsp σ w0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₄».«mem_DDsp» := P2M_Formalism_MainNotions_BridgeLemma__mem_DDsp_7e01339c66f2
