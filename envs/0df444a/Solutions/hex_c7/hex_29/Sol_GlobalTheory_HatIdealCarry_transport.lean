-- Prove2me | solution 1 for GlobalTheory.HatIdealCarry.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:17:11.975277+00:00
-- url     : https://prove2.me/submissions/4bdfe26d-cf73-4db4-a161-4bacaf89b66d

import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_67.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeMapIdealMulTransport
import Theorems.hex_14.hex_97.Thm_GlobalTheory_HatIdealCarry_transportGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HatIdealCarry
namespace GlobalTheory.HatIdealCarry
theorem _root_.solution : ∀ {D : D7} {n : ℕ} (uf : GL (Fin n) (Lev.EAf D)) (L Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)), (∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) L → uf.val *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) → ∀ (𝔪 : Ideal (𝓞 D.host.E)) (y : Fin n → Lev.EAf D), y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (𝔪 • L) → uf.val *ᵥ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (𝔪 • Λ) :=
  fun uf L Λ hL 𝔪 y hy => transportGen uf.val L Λ hL 𝔪 y hy
end GlobalTheory.HatIdealCarry
