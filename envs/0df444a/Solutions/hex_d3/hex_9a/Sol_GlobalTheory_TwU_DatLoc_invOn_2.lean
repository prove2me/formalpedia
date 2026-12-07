-- Prove2me | solution 2 for GlobalTheory.TwU.DatLoc.invOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:55.642121+00:00
-- url     : https://prove2.me/submissions/d4c27501-13d0-4bdb-9d29-7db47f98d6c2

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Theorems.hex_7d.hex_3b.Thm_GlobalTheory_TwU_DatLoc_add_halfBO
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {a b : ℕ} {SS : Finset (HeightOneSpectrum (𝓞 D.host.E))} {cl : ℕ}
  {N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
namespace GlobalTheory.TwU
namespace DatLoc
theorem _root_.solution {Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ} (h : DatLoc D cc SS cl N N' Ξ) {ι : Type} [Fintype ι]
    (emb : ι → D.host.E →+* ℂ) (δ : ℂ) (hinj : Function.Injective (embH (a := a) (b := b) emb δ)) :
    InvOn (AC emb δ (aaOf D cc) SS N N' cl) (BC emb δ (aaOf D cc) SS N N' cl) (onV emb δ Ξ) := by
  have hon : ∀ x, onV emb δ Ξ (embH emb δ x) = Ξ x := by
    intro x
    have hx : ∃ y, embH emb δ y = embH emb δ x := ⟨x, rfl⟩
    unfold onV
    rw [dif_pos hx]
    exact congrArg Ξ (hinj hx.choose_spec)
  rintro _ ⟨x, -, rfl⟩ _ - ⟨m, hm, rfl⟩
  rw [← map_add, hon, hon]
  exact h.add_halfBO x m hm
end DatLoc
end GlobalTheory.TwU
