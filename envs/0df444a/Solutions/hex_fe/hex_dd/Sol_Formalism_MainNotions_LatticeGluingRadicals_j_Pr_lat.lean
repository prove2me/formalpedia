-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_Pr_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:12:30.951399+00:00
-- url     : https://prove2.me/submissions/4a5fb48b-bfec-40ce-8df0-d1a62e52114e

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_3c.hex_88.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_le
import Theorems.hex_ec.hex_52.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_sup
import Theorems.hex_bd.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_sat_cancel
import Theorems.hex_2d.hex_60.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_inf
import Theorems.hex_3a.hex_5b.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_smul_inj
import Theorems.hex_9d.hex_84.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {Hs Θ : Submodule E S.V} (hΘ : Θ ≤ Hs) (han : ∀ x ∈ Hs, S.hT x x = 0 → x = 0)
    {L : Submodule (𝓞 E) S.V} (hfg : L.FG) (hspan : spanE S L = Hs) :
    (h_Pr L Hs Θ).FG ∧ spanE S (h_Pr L Hs Θ) = Hs ⊓ orth S Θ := by
  obtain ⟨hsum, hdisj⟩ := j_split hΘ han
  have hdisj' : (Hs ⊓ orth S Θ) ⊓ Θ = ⊥ := by rw [inf_comm]; exact hdisj
  have hSpH : Hs ⊓ orth S Θ ≤ Hs := inf_le_left
  have sM : spanE S (L ⊓ toO S Θ) = Θ := h_span_inf (by rw [hspan]; exact hΘ)
  have sN : spanE S (L ⊓ toO S (Hs ⊓ orth S Θ)) = Hs ⊓ orth S Θ := h_span_inf (by rw [hspan]; exact hSpH)
  have fN : (L ⊓ toO S (Hs ⊓ orth S Θ)).FG := g_fg_le hfg inf_le_left
  have hNP : L ⊓ toO S (Hs ⊓ orth S Θ) ≤ h_Pr L Hs Θ := fun x hx => ⟨Submodule.mem_sup_left hx.1, hx.2⟩
  have sMN : spanE S ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) = Hs := by
    rw [h_span_sup, sM, sN, hsum]
  have cL : g_Comm L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) :=
    g_Comm_of_span hfg (by rw [sMN, hspan])
  refine ⟨?_, le_antisymm (h_span_le inf_le_right) (by rw [← sN]; exact Submodule.span_mono hNP)⟩
  obtain ⟨d, hd, hdL⟩ := cL
  apply Submodule.fg_of_fg_map_injective (LinearMap.lsmul (𝓞 E) S.V d) (h_smul_inj d hd)
  refine g_fg_le fN ?_
  rintro _ ⟨s, hs, rfl⟩
  show d • s ∈ L ⊓ toO S (Hs ⊓ orth S Θ)
  obtain ⟨x, hx, θ, hθ, e⟩ := Submodule.mem_sup.1 hs.1
  obtain ⟨m, hm, n, hn, e2⟩ := Submodule.mem_sup.1 (hdL x hx)
  have h1 : d • s = n := by
    apply h_sat_cancel hdisj' ((toO S (Hs ⊓ orth S Θ)).smul_mem d hs.2) hn.2 (zero_mem Θ)
      (add_mem hm.2 ((toO S Θ).smul_mem d hθ) : m + d • θ ∈ Θ)
    rw [add_zero, ← e, smul_add, ← e2]; abel
  rw [h1]; exact hn
end Formalism.MainNotions.LatticeGluingRadicals
