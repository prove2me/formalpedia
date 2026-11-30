-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_step_0ee0dd65036a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:17.429722+00:00
-- url     : https://prove2.me/submissions/0c5cb02d-9e87-4953-8bad-8ec3542616f1

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
import Theorems.hex_0d.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finite_of_subsingleton_a74f356a332d
import Theorems.hex_e9.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_add_nonneg_of_le_d79ce41382ec
import Theorems.hex_97.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechHc_punit_64d0eab4f2a1
import Theorems.hex_5c.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_devissage_fcbba29e6e8f
import Theorems.hex_d6.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_idealSub_finite_e5a20a2262b9
import Theorems.hex_61.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_quotSES_87cc48739347


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
theorem _root_.solution (hFree : KH.TheoremSFreeStatement) (hSES : KH.CechSESStatement)
    (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S) (n : ℕ) (ih : FinVanAt S K ι (n + 1)) :
    FinVanAt S K ι n := by
  intro N _ _ _ _ 𝓝 hfin hgr
  refine devissage hPF hS (fun (N : Type) [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N] [IsScalarTower S (MRingOver S ι) N] (𝓝 : (K → ℤ) → Submodule S N) => (∀ c : K → ℤ, Module.Finite S (KH.cechHc ι 𝓝 c n)) ∧
    (1 ≤ n → ∃ c₀ : ℤ, ∀ c : K → ℤ, (∀ k, c₀ ≤ c k) → Subsingleton (KH.cechHc ι 𝓝 c n)))
    ⟨fun c => finite_of_subsingleton _ (cechHc_punit c n), fun _ => ⟨0, fun c _ => cechHc_punit c n⟩⟩
    ?_ ?_ N 𝓝 hfin hgr
  · intro M' _ _ _ _ M _ _ _ _ M'' _ _ _ _ 𝓜' 𝓜 𝓜'' g h hg' hg hg'' hgg hhg hinj hsurj hex ⟨f', v'⟩ ⟨f'', v''⟩
    have hs := hSES S K ι M' M M'' 𝓜' 𝓜 𝓜'' g h hg' hg hg'' hgg hhg hinj hsurj hex
    refine ⟨fun c => (hs c n).2.2.1 hS (f' c) (f'' c), fun hn => ?_⟩
    obtain ⟨c₁, h₁⟩ := v' hn
    obtain ⟨c₂, h₂⟩ := v'' hn
    exact ⟨max c₁ c₂, fun c hc => (hs c n).1 (h₁ c fun k => le_of_max_le_left (hc k))
      (h₂ c fun k => le_of_max_le_right (hc k))⟩
  · intro 𝔭 _ hhom e
    obtain ⟨hgN, hgF, hgQ, hgi, hgq, hinj, hsurj, hex⟩ := quotSES 𝔭 hhom e
    have hs := hSES S K ι (idealSub 𝔭) (MRingOver S ι ⧸ (⊥ : Ideal (MRingOver S ι))) (MRingOver S ι ⧸ 𝔭)
      _ (fun d => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (d + e)) (fun d => KH.quotPart S 𝔭 (d + e))
      (idealSub 𝔭).subtype (quotMap 𝔭) hgN hgF hgQ hgi hgq hinj hsurj hex
    obtain ⟨fN, vN⟩ := ih (idealSub 𝔭) _ (idealSub_finite hS 𝔭) hgN
    refine ⟨fun c => (hs c n).2.2.2.1 hS ((hFree S K ι e).1 c n) (fN c), fun hn => ?_⟩
    obtain ⟨c₁, h₁⟩ := vN (Nat.le_succ_of_le hn)
    refine ⟨max c₁ (∑ l, |e l|), fun c hc => (hs c n).2.1 ?_ (h₁ c fun k => le_of_max_le_left (hc k))⟩
    exact (hFree S K ι e).2.1 c n hn
      (add_nonneg_of_le e c fun k => le_of_max_le_right (hc k))
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
