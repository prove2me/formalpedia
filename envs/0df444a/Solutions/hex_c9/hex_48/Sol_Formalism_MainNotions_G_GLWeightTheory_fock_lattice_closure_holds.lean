-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.fock_lattice_closure_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:45.761668+00:00
-- url     : https://prove2.me/submissions/5b9d63c5-894b-4487-a543-824ca34045ae

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Theorems.hex_14.hex_51.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_zero_mem
import Theorems.hex_91.hex_f7.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_add_mem
import Theorems.hex_1a.hex_56.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_smul_mem
import Theorems.hex_8f.hex_fd.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_monomial_iff
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_iff_monomials
import Theorems.hex_f7.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_linear_map_closed
import Theorems.hex_67.hex_75.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_monomial_rescale
import Theorems.hex_5d.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_integral_poly_iff_coeff
import Theorems.hex_2b.hex_eb.Thm_Formalism_MainNotions_G_GLWeightTheory_integer_monomial_mem_integral
import Theorems.hex_54.hex_70.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_poly_linear_map_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (hV : ValuationProperties p O) : FockLatticeClosure p O :=
  fun _ => ⟨fock_lattice_zero_mem hV, fun _ _ => fock_lattice_add_mem hV, fun o _ => fock_lattice_smul_mem hV o,
  fun m c => fock_lattice_monomial_iff hV m c, fock_lattice_iff_monomials hV, fun u h F hF => fock_lattice_linear_map_closed hV u h F hF,
  fun m m' c z h hz => fock_lattice_monomial_rescale hV m m' c z h hz, fun u h F hF => integral_poly_linear_map_closed u h F hF,
  fun m z => integer_monomial_mem_integral m z, mem_integral_poly_iff_coeff⟩
end Formalism.MainNotions.G.GLWeightTheory
