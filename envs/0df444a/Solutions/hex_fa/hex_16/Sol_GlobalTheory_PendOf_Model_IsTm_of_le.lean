-- Prove2me | solution 1 for GlobalTheory.PendOf.Model.IsTm.of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:11.389165+00:00
-- url     : https://prove2.me/submissions/859140f5-87cd-49d9-866d-6c1de74d4896

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
omit [IsAlgClosure E Ω]
namespace GlobalTheory.PendOf.Model
namespace IsTm
theorem _root_.solution {χ χ' ψ : Ine (F := E) A →* ℂˣ} (h : IsTm χ) (h' : IsTm χ')
    (hle : ∀ σ, χ σ = 1 → χ' σ = 1 → ψ σ = 1) : IsTm ψ :=
  ⟨Subgroup.isOpen_mono (H₁ := χ.ker ⊓ χ'.ker) (H₂ := ψ.ker) (fun σ hσ => hle σ hσ.1 hσ.2) (h.1.inter h'.1),
    fun σ hσ => hle σ (h.2 σ hσ) (h'.2 σ hσ)⟩
end IsTm
end GlobalTheory.PendOf.Model
