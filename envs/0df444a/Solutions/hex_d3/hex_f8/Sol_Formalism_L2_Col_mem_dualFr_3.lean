-- Prove2me | solution 3 for Formalism.L2.Col.mem_dualFr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:03:19.954582+00:00
-- url     : https://prove2.me/submissions/7224552a-211d-4f44-b1e3-48dd48b91b4c

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem solution (M : Submodule (𝓞 K) (Fin n → K)) (φ : Fin n → K) :
    φ ∈ dualFr M ↔ ∀ x ∈ M, φ ⬝ᵥ x ∈ (1 : Submodule (𝓞 K) K) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
