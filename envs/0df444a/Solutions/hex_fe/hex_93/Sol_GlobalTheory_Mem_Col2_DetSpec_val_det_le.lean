-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DetSpec.val_det_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:41.59764+00:00
-- url     : https://prove2.me/submissions/a75a5aa4-84a9-47a8-8bec-6b43793ebf05

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {n : ℕ}
namespace GlobalTheory.Mem.Col2.DetSpec
theorem _root_.solution {M : Matrix (Fin n) (Fin n) K} (h : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  let M' : Matrix (Fin n) (Fin n) v.valuationSubring := fun i j => ⟨M i j, h i j⟩
  have e : M.det = (M'.det : v.valuationSubring) := by
    rw [← ValuationSubring.subtype_apply, RingHom.map_det]
    rfl
  rw [e]
  exact M'.det.2
end GlobalTheory.Mem.Col2.DetSpec
