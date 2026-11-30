-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:01:21.095553+00:00
-- url     : https://prove2.me/submissions/29d9f56e-ce07-4825-82cb-10cbacac34fe

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_ae.hex_2e.Thm_GlobalTheory_ZM_FormsFamily_map_vanIdeal_of_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution [Finite Hh] (d : ℕ) (p : Hh → σ → R) (B : Type) [CommRing B] [Algebra R B]
    [Module.Flat R B] :
    (vanIdeal d p).map (map (algebraMap R B)) = vanIdeal d fun h i => algebraMap R B (p h i) :=
  map_vanIdeal_of_ker B d p (baseChange_ker B _)
end GlobalTheory.ZM.FormsFamily
