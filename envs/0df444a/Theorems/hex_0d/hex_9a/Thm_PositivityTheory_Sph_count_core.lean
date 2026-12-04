-- Prove2me | Theorems.hex_0d.hex_9a.Thm_PositivityTheory_Sph_count_core
-- name    : PositivityTheory.Sph.count_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:18.325312+00:00
-- url     : https://prove2.me/theorems/0d9a050e-8cc4-53d2-9159-fc9672648ac7
-- title:
--   Sph: count core
-- statement:
--   The Sph construction uses the count core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L90-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L90-L165

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]

theorem PositivityTheory.Sph.count_core {U P K : Subgroup G} (hPU : P ≤ U) {f f' : G → ℂ} (f1 : f 1 = 1) (f1' : f' 1 = 1)
    (hf : ∀ p ∈ P, ∀ g ∈ U, ∀ k ∈ K, f (p * g * k) = f p * f g)
    (hf' : ∀ p ∈ P, ∀ g ∈ U, ∀ k ∈ K, f' (p * g * k) = f' p * f' g)
    (hmod : ∀ p ∈ P, f p * f' p * (((P ⊓ K).map (MulAut.conj p).toMonoidHom).relIndex (P ⊓ K) : ℂ) =
      (((P ⊓ K).map (MulAut.conj p⁻¹).toMonoidHom).relIndex (P ⊓ K) : ℂ))
    {A B : Set (G ⧸ (P ⊓ K))} (hA : A.Finite) (hB : B.Finite)
    (hBP : ∀ e ∈ B, Quotient.out e ∈ P)
    (hAB : ∀ d ∈ A, orb (P ⊓ K) (Quotient.out d)⁻¹ ⊆ B) (hBA : ∀ e ∈ B, orb (P ⊓ K) (Quotient.out e)⁻¹ ⊆ A) :
    ∑ᶠ d ∈ A, f' (Quotient.out d) = ∑ᶠ e ∈ B, f (Quotient.out e) := by sorry
