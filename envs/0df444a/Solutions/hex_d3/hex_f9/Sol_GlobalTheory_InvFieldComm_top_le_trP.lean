-- Prove2me | solution 1 for GlobalTheory.InvFieldComm.top_le_trP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:43.153184+00:00
-- url     : https://prove2.me/submissions/91d1c238-9f15-4dbc-94d4-eec91ce2cc88

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_ad.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldsCommuteOfCommGroupScheme
import Theorems.hex_dd.hex_0d.Thm_GlobalTheory_InvFieldComm_dual_pt
import Theorems.hex_15.hex_a2.Thm_GlobalTheory_InvFieldComm_fst_trP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvFieldComm
variable {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
variable {S : Type} [CommRing S]
namespace GlobalTheory.InvFieldComm
theorem _root_.solution (φ : R →+* S) (g : Sp S ⟶ G.left) (hg : g ≫ G.hom = spMap φ) (v : TanM (𝟙 (Sp R)) G)
    (O : G.left.Opens) (hO : ⊤ ≤ g ⁻¹ᵁ O) : ⊤ ≤ trP G φ g hg v ⁻¹ᵁ O := by
  intro x _
  rw [← dual_pt x]
  show (spMap (fstH S) ≫ trP G φ g hg v) _ ∈ O
  rw [fst_trP]
  exact hO (Set.mem_univ _)
end GlobalTheory.InvFieldComm
