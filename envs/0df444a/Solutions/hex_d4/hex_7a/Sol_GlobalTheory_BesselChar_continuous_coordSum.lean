-- Prove2me | solution 1 for GlobalTheory.BesselChar.continuous_coordSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:50:21.318688+00:00
-- url     : https://prove2.me/submissions/162ce3e6-cfd9-4a78-8959-f82e553d150a

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_79.hex_94.Thm_GlobalTheory_BesselChar_continuous_superSum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}
namespace GlobalTheory.BesselChar
theorem _root_.solution [TopologicalSpace R] [IsTopologicalRing R] (c : Fin ρ → R) (L : Matrix (Fin ρ) (Fin n) R)
    (E : Matrix (Fin n) (Fin ρ) R) (z : Fin n → R) : Continuous (coordSum c L E z) := by
  have hm : Continuous fun M : Matrix (Fin n) (Fin n) R => L * (M - 1) :=
    continuous_const.matrix_mul (continuous_id.sub continuous_const)
  exact continuous_superSum c (hm.matrix_mul continuous_const) (hm.matrix_mulVec continuous_const)
end GlobalTheory.BesselChar
