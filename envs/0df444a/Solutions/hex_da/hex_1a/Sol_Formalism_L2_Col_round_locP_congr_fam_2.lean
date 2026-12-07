-- Prove2me | solution 2 for Formalism.L2.Col.round_locP_congr_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:02:18.664997+00:00
-- url     : https://prove2.me/submissions/b9990815-ee13-482c-b974-f162aba68fd7

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_localization_le_of_le_localization
import Theorems.hex_43.hex_ae.Thm_Formalism_L2_Col_tauLat_le_locP
import Theorems.hex_6c.hex_07.Thm_Formalism_L2_Col_dualFr_le_locP
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ff.hex_95.Thm_Formalism_L2_DIV_basisAtEx
import Theorems.hex_24.hex_d8.Thm_Formalism_L2_DIV_du_dualFr_lattice
import Theorems.hex_bd.hex_74.Thm_Formalism_L2_DIV_nabDelLoc
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K)
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (w : HeightOneSpectrum (𝓞 K))
    {L L' : ι → Submodule (𝓞 E) (Fin n → E)}
    (hL : ∀ τ, Submodule.IsLattice E (L τ)) (hL' : ∀ τ, Submodule.IsLattice E (L' τ))
    (h : ∀ τ, (∀ x ∈ L τ, ∃ s : 𝓞 E, RingOfIntegers.mapRingHom (emb τ) s ∉ w.asIdeal ∧ s • x ∈ L' τ) ∧
      ∀ x ∈ L' τ, ∃ s : 𝓞 E, RingOfIntegers.mapRingHom (emb τ) s ∉ w.asIdeal ∧ s • x ∈ L τ) :
    localization₂ w.asIdeal (delK lam fun τ => dualFr (tauLat emb τ (L τ))) =
      localization₂ w.asIdeal (delK lam fun τ => dualFr (tauLat emb τ (L' τ))) := by
  have hA : ∀ τ, Submodule.IsLattice K (tauLat emb τ (L τ)) := fun τ => tauLatLattice E K ι n emb τ _ (hL τ)
  have hA' : ∀ τ, Submodule.IsLattice K (tauLat emb τ (L' τ)) := fun τ => tauLatLattice E K ι n emb τ _ (hL' τ)
  have hM : ∀ τ, Submodule.IsLattice K (dualFr (tauLat emb τ (L τ))) := fun τ => du_dualFr_lattice basisAtEx _ (hA τ)
  have hM' : ∀ τ, Submodule.IsLattice K (dualFr (tauLat emb τ (L' τ))) := fun τ => du_dualFr_lattice basisAtEx _ (hA' τ)
  have hloc : ∀ τ, localization₂ w.asIdeal (dualFr (tauLat emb τ (L τ))) = localization₂ w.asIdeal (dualFr (tauLat emb τ (L' τ))) := by
    intro τ
    apply le_antisymm
    · exact localization_le_of_le_localization w (dualFr_le_locP w (hA' τ).fg (tauLat_le_locP emb w τ (h τ).2))
    · exact localization_le_of_le_localization w (dualFr_le_locP w (hA τ).fg (tauLat_le_locP emb w τ (h τ).1))
  choose B hB using fun τ => basisAtEx K n _ (hM τ) w
  have hB' : ∀ τ, IsBasisAt w (dualFr (tauLat emb τ (L' τ))) (B τ) := fun τ => (hloc τ).symm.trans (hB τ)
  have h1 := nabDelLoc K ι n lam _ hM w B hB
  have h2 := nabDelLoc K ι n lam _ hM' w B hB'
  ext x
  change (∃ s, s ∈ w.asIdeal.primeCompl ∧ (s • x).1 ∈ delP lam _) ↔ (∃ s, s ∈ w.asIdeal.primeCompl ∧ (s • x).1 ∈ delP lam _)
  have e : x.1 ∈ localization₂ w.asIdeal (delP lam fun τ => dualFr (tauLat emb τ (L τ))) ↔
      x.1 ∈ localization₂ w.asIdeal (delP lam fun τ => dualFr (tauLat emb τ (L' τ))) := by rw [h1.2, h2.2]
  exact e
end Formalism.L2.Col
