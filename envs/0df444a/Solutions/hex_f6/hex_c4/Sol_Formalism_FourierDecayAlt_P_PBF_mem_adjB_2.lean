-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBF.mem_adjB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:53.785218+00:00
-- url     : https://prove2.me/submissions/e1e6d750-a4a0-4d23-93ea-9f6e4f06e9f4

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {U : Submodule ℂ V} {β : V → V → ℂ}
theorem solution {hβ : SesqCls U β} {a : Q.Pr V} :
    a ∈ adjB U β hβ ↔ (∀ x ∈ U, a.1 x ∈ U) ∧ (∀ x ∈ U, a.2.unop x ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, β (a.1 x) y = β x (a.2.unop y) := by 
  exact Iff.rfl
