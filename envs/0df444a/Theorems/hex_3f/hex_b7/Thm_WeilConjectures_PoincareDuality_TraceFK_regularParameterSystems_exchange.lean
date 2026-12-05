-- Prove2me | Theorems.hex_3f.hex_b7.Thm_WeilConjectures_PoincareDuality_TraceFK_regularParameterSystems_exchange
-- name    : WeilConjectures.PoincareDuality.TraceFK.regularParameterSystems_exchange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:55.709553+00:00
-- url     : https://prove2.me/theorems/3fb7645f-06ad-5b01-a4eb-7f70da4ae683
-- title:
--   Exchanging regular systems of parameters
-- statement:
--   In a noetherian local ring of dimension $n$, any two regular sequences of length $n$ are connected by a chain of elementary exchanges through systems of parameters.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XVIII (P. Deligne), Lemme 2.5, p. 356 (PDF p. 363): two systems of parameters of a Cohen–Macaulay local ring are joined by a chain changing one parameter at a time. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExchange

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open Relation RingTheory.Sequence Submodule IsLocalRing

theorem WeilConjectures.PoincareDuality.TraceFK.regularParameterSystems_exchange {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {n : ℕ} (hd : ringKrullDim R = n)
    {a b : List R} (ha : IsRegular R a) (hb : IsRegular R b)
    (hla : a.length = n) (hlb : b.length = n) :
    ReflTransGen (fun s t ↦ RegularParameterStep R s t ∧
      (Ideal.ofList s).radical = maximalIdeal R ∧ (Ideal.ofList t).radical = maximalIdeal R) a b := by sorry
