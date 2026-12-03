-- Prove2me | solution 1 for GlobalTheory.SHColim.isLocalHom_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:40.508114+00:00
-- url     : https://prove2.me/submissions/f6380216-80b3-4eee-a410-b4c13cdeb3f3

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
import Definitions.hex_95.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomExtLocalization
import Definitions.hex_e7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleLocalizedPiecesTrans
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
import Definitions.hex_d0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StrictlyHenselianIsColimit
import Theorems.hex_6b.hex_1c.Thm_GlobalTheory_SHColim_isLocalHom_of_le
import Theorems.hex_6a.hex_76.Thm_GlobalTheory_SHColim_rho_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.SHColim
attribute [instance] SHD.ring SHD.alg SHD.hens SHD.loc
variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
namespace GlobalTheory.SHColim
theorem _root_.solution {B B' : Subalgebra ℤ A} (h : B ≤ B') : IsLocalHom (trans h) :=
  isLocalHom_of_le _ fun x hx => by
    rw [← residue_eq_zero_iff]
    apply (σ A B').injective
    rw [map_zero]
    change ρ A B' (trans h x) = 0
    rw [trans_rho, rho_eq_zero x hx]
end GlobalTheory.SHColim
