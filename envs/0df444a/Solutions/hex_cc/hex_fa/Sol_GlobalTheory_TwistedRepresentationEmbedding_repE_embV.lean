-- Prove2me | solution 1 for GlobalTheory.TwistedRepresentationEmbedding.repE_embV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:49:56.427249+00:00
-- url     : https://prove2.me/submissions/b866fdfe-bd30-4f00-b1a9-6e7feb830e2a

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullRepTwist
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_d3.hex_85.Thm_PI_QnHermHaar_repE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistedRepresentationEmbedding
open Module
namespace GlobalTheory.TwistedRepresentationEmbedding
theorem _root_.solution {K G : Type} [Field K] [Group G] {N : ℕ} (σ : K →+* ℂ) (ρ : Representation K G (Fin N → K)) (g : G)
    (v : Fin N → K) : repE σ ρ g (embV σ N v) = embV σ N (ρ g v) := by
  funext k
  change (Matrix.toLin' ((LinearMap.toMatrix' (ρ g)).map σ)) (fun j => σ (v j)) k = σ (ρ g v k)
  have h := RingHom.map_mulVec σ (LinearMap.toMatrix' (ρ g)) v k
  rw [LinearMap.toMatrix'_mulVec] at h
  rw [Matrix.toLin'_apply, h]
  rfl
end GlobalTheory.TwistedRepresentationEmbedding
