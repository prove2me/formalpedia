-- Prove2me | solution 1 for GlobalTheory.TorRef.asm_hasCones_fine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:40:42.873487+00:00
-- url     : https://prove2.me/submissions/be8e3381-c616-4e4e-be3f-370081786f2c

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletionStatement
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationExistsOfComponents
import Theorems.hex_75.hex_95.Thm_GlobalTheory_Forms_projective_of_int
import Theorems.hex_df.hex_86.Thm_GlobalTheory_T_formally_unramified_etale_completion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.TorRef
theorem _root_.solution {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l}
    {Z : GMod Xo c} {φs : InvFun ℤ} {𝒩 : Finset ℕ} {φ : InvFun (𝓞 E)} (hφ : Refines H (min D.p D.q) φs 𝒩 φ)
    (hZ : HasCones (ConeO H φ) Z) : HasCones (fun _ _ _ _ _ γ => ∀ N ∈ 𝒩, IsFine N γ) Z := by
  intro z
  obtain ⟨R, i1, i2, i3, ξ, t, hm, P, m, γ, hCN, hz, het, hfu, hti, hcn, hin⟩ := hZ z
  have hrk := GlobalTheory.T.formally_unramified_etale_completion E H D l Xo c Z R ξ t hm P hCN het hfu hti
  haveI : Module.Projective (𝓞 E) P.D.toPre.X := GlobalTheory.Forms.projective_of_int (𝓞 E) P.D.toPre.X
  exact ⟨R, i1, i2, i3, ξ, t, hm, P, m, γ, hCN, hz, het, hfu, hti, (hφ.2.2.2.2.2 _ hrk m γ hcn).2, hin⟩
end GlobalTheory.TorRef
