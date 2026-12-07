-- Prove2me | Theorems.hex_38.hex_2a.Thm_GlobalTheory_PlaneWitt_exists_cons_front
-- name    : GlobalTheory.PlaneWitt.exists_cons_front
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:04:05.332292+00:00
-- url     : https://prove2.me/theorems/382a4064-10dc-5460-9f83-ed45e532e40a
-- title:
--   Plane Witt: exists cons front
-- statement:
--   The Plane Witt construction uses the exists cons front property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWittFrameFirstColumn.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWittFrameFirstColumn.lean#L30-L55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_25.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameFirstColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneWitt
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open Formalism.UG (cT)

theorem GlobalTheory.PlaneWitt.exists_cons_front {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {s : K →+* K}
    (B : V →ₛₗ[s] V →ₗ[K] K) (hs : ∀ u v, B u v = s (B v u)) {r : ℕ} {x y : Fin r → V}
    (hx : ∀ i j, B (x i) (x j) = 0) (hy : ∀ i j, B (y i) (y j) = 0)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0) {z w₀ : V}
    (hxz : ∀ i, B (x i) z = 0) (hyz : ∀ i, B (y i) z = 0) (hzz : B z z = 0) (hw₀ : B z w₀ = 1) :
    ∃ w : V, (∀ i j, B ((Fin.cons z x : Fin (r + 1) → V) i) ((Fin.cons z x : Fin (r + 1) → V) j) = 0) ∧
      (∀ i j, B ((Fin.cons w y : Fin (r + 1) → V) i) ((Fin.cons w y : Fin (r + 1) → V) j) = 0) ∧
      ∀ i j, B ((Fin.cons z x : Fin (r + 1) → V) i) ((Fin.cons w y : Fin (r + 1) → V) j) = if i = j then 1 else 0 := by sorry
