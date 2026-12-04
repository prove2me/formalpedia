-- Prove2me | solution 1 for GlobalTheory.TypePrimeSplit.typePrime_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:01:04.592816+00:00
-- url     : https://prove2.me/submissions/9c945d8d-100f-41a1-949c-ec0c735e33c8

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_f1.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_FinrankOE
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimePlacesIsSplitPlace
import Theorems.hex_64.hex_91.Thm_GlobalTheory_TypePrimeSplit_isSplitPl_of_card
import Theorems.hex_f7.hex_32.Thm_GlobalTheory_TameLabels_normV_eq_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
open scoped Pointwise
open GlobalTheory GlobalTheory.TypePrimeSplit
namespace GlobalTheory.TypePrimeSplit
theorem _root_.solution :
    ∀ (D : D7) (k : Fin 2) (v : PlE D.host), v ∈ placesOver D.host.E (D.host.g k) → IsSplitPl D.host v :=
  fun D k v hv => isSplitPl_of_card D.host v (D.host.g_prime k)
    (GlobalTheory.TameLabels.normV_eq_of_split (D.host.g_prime k) (D.nd.g_split k) hv)
end GlobalTheory.TypePrimeSplit
