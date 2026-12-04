-- Prove2me | solution 1 for Formalism.IndefR.NX.bsupOfIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:59.117484+00:00
-- url     : https://prove2.me/submissions/5e6a065c-c950-4020-bb45-6780f9edc97f

import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_RatDatOfReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : Formalism.L2.DIV.FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.IndefR.NX
theorem _root_.solution {O M N : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [AddCommGroup N] [Module O M] [Module O N]
    (e : M →+ N) (B : Submodule O M) (B' : Submodule O N) (h : ∀ x, x ∈ B ↔ e x ∈ B') :
    ∃ c : O, c ≠ 0 ∧ (∀ x, x ∈ B → c • e x ∈ B') ∧ (∀ x, e x ∈ B' → c • x ∈ B) :=
  ⟨1, one_ne_zero, fun x hx => by rw [one_smul]; exact (h x).1 hx, fun x hx => by rw [one_smul]; exact (h x).2 hx⟩
end Formalism.IndefR.NX
