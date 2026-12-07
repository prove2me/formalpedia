-- Prove2me | solution 2 for Formalism.UG.P.tjcosets_mem_par
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:22:20.091502+00:00
-- url     : https://prove2.me/submissions/209109c3-6ef9-4d4d-96d7-788a02612aeb

import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ad.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_TjcosetsFF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.UG Formalism.UG.P
variable {𝔽 : Type} [Field 𝔽]
theorem solution [Finite 𝔽] (n j : ℕ) (g : GL (Fin n) 𝔽) :
    g ∈ tjcosets_par n j ↔
      ∀ a b : Fin n, (a : ℕ) < j → j ≤ (b : ℕ) → (g : Matrix (Fin n) (Fin n) 𝔽) a b = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
