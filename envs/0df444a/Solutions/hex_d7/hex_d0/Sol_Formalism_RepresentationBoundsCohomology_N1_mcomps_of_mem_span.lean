-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.mcomps_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:07:39.513586+00:00
-- url     : https://prove2.me/submissions/3326d82c-c523-49f6-a8d9-c224c5a46c2d

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Theorems.hex_d3.hex_46.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_zero
import Theorems.hex_aa.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_add
import Theorems.hex_8e.hex_3f.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_smul
import Theorems.hex_52.hex_ae.Thm_P2M_Formalism_RepresentationBoundsCohomology_N1_mcomps___96458dd99d10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution (hℓ : 0 < ℓ) (hε : φA ε = ε ^ ℓ)
    (hU : ∀ g : A, ∃! e : Fin ℓ → A, g = ∑ i : Fin ℓ, ε ^ (i : ℕ) * φA (e i))
    {x : D} (hx : x ∈ Submodule.span A (Φ '' (N'' : Set D'))) : MComps ε Φ N'' ℓ x := by
  let T : Submodule A D :=
    { carrier := {x | MComps ε Φ N'' ℓ x}
      add_mem' := fun ha hb => mcomps_add ε Φ N'' ha hb
      zero_mem' := mcomps_zero ε Φ N''
      smul_mem' := fun r _ hx => mcomps_smul φA ε Φ N'' hΦ hℓ hε hU r hx }
  have hle : Submodule.span A (Φ '' (N'' : Set D')) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact mcomps_Φ φA ε Φ N'' hΦ hℓ hn
  exact hle hx
end Formalism.RepresentationBoundsCohomology.N1
