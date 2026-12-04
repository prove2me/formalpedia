-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.exists_cyclic_layer_dvd_localDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:59:29.090643+00:00
-- url     : https://prove2.me/submissions/1c67d202-4ba1-4689-b948-ca81226d215e

import Mathlib
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
import Theorems.hex_39.hex_71.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_dvd_finrank_cyclotomicLayer
import Theorems.hex_cc.hex_ad.Thm_GroundTheory_ProfCoh_CyclotomicLayer_cyclotomicLayer_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (K : FiniteSubfield)
    (S : Finset (HeightOneSpectrum (𝓞 K.1))) {m : ℕ} (hm : m ≠ 0) :
    ∃ (E : FiniteSubfield) (_ : Fact (K ≤ E)), IsGalois K.1 E.1 ∧ IsCyclic Gal(E.1/K.1) ∧
      E.1 ≤ K.1 ⊔ zhatField ∧
      ∀ v ∈ S, ∀ w : SemiLocal.PlacesOver E.1 v,
        m ∣ Module.finrank (v.adicCompletion K.1) (w.1.adicCompletion E.1) := by
  obtain ⟨r, hr⟩ := exists_dvd_finrank_cyclotomicLayer K S hm
  exact ⟨cyclotomicLayer K r, inferInstance, inferInstance, inferInstance, cyclotomicLayer_le K r, hr⟩
end GroundTheory.ProfCoh.CyclotomicLayer
