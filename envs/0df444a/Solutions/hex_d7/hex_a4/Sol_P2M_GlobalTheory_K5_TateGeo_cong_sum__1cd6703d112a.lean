-- Prove2me | solution 1 for P2M_GlobalTheory_K5_TateGeo_cong_sum__1cd6703d112a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:10:52.462068+00:00
-- url     : https://prove2.me/submissions/c7842bad-1d94-4952-b1ff-97e4ed06453f

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmallTracesSubgroupGaloisTowerTopStatement
import Definitions.hex_1c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximationStatement
import Definitions.hex_32.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKills
import Theorems.hex_2e.hex_b0.Thm_P2M_GlobalTheory_K5_TateGeo_cong_refl__42b9f64cd994
import Theorems.hex_98.hex_b5.Thm_P2M_GlobalTheory_K5_TateGeo_cong_add__3169e1705a77

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TateGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TateGeo
theorem _root_.solution {k : ℕ} {ι : Type*} (s : Finset ι) (f f' : ι → Ω)
    (h : ∀ i ∈ s, Cong p k (f i) (f' i)) : Cong p k (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cong_refl' (p := p) k (0 : Ω)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact cong_add' (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end GlobalTheory.K5.TateGeo
