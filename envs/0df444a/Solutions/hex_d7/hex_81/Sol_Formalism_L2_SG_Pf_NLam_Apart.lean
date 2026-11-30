-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NLam_Apart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:04:33.667139+00:00
-- url     : https://prove2.me/submissions/c4633f4f-ca30-47b2-9f59-2cbad34a9fb0

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_50.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
import Theorems.hex_5c.hex_d9.Thm_P2M_Formalism_L2_SG_Pf_gmap_span__9c7d7654c630
import Theorems.hex_06.hex_12.Thm_Formalism_L2_SG_Pf_NLam_XLam
import Theorems.hex_82.hex_87.Thm_Formalism_L2_SG_Pf_NLamAlt
import Theorems.hex_18.hex_71.Thm_Formalism_L2_SG_Pf_sup_span_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) (hL : IsLift Λ F) :
    Formalism.HermitianLatticesTheory.gmap n (Apart Λ F) = Apart Λ F := by
  rw [Apart, gmap_sup', NLam_XLam hn, gmap_span', Set.image_singleton]
  have : n F.zt = F.zt + (n F.zt - F.zt) := by abel
  rw [this, sup_span_shift (NLamAlt hn hL)]
end Formalism.L2.SG.Pf
