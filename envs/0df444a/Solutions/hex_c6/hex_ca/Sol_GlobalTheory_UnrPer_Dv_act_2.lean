-- Prove2me | solution 2 for GlobalTheory.UnrPer.Dv_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:07.61197+00:00
-- url     : https://prove2.me/submissions/789644a9-a4b4-4ae1-a75d-dee099de0cc3

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOne
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open GlobalTheory GlobalTheory.UnrPer
open GlobalTheory.UnramifiedCrys
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {R : Type} [CommRing R] [IsDomain R] [CharP R p]
  [PerfectRing R p] (ρ : G →* (R ≃+* R)) {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.UnrPer
theorem _root_.solution (g : G) {N : ℕ} {M : Matrix n n (WittVector p R)} (h : Dv p N M) :
    Dv p N (act ρ g M) := fun i j => by
  have := map_dvd (WittVector.map (ρ g).toRingHom) (h i j)
  rwa [map_pow, map_natCast] at this
end GlobalTheory.UnrPer
