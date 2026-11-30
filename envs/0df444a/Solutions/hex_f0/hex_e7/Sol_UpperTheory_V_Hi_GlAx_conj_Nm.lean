-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.conj_Nm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:42:18.658446+00:00
-- url     : https://prove2.me/submissions/402e12d2-4b68-4615-b2a1-8ec9e2353fde

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_8f.hex_c1.Thm_UpperTheory_V_Hi_GlAx_conj_low
import Theorems.hex_75.hex_53.Thm_UpperTheory_V_Hi_GlAx_low_sub_one
import Theorems.hex_04.hex_70.Thm_UpperTheory_V_Hi_GlAx_mem_Kc
import Theorems.hex_20.hex_9e.Thm_UpperTheory_V_Hi_GlAx_conj_Kc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {t : Fin n → kˣ} {a : Fin n → ℤ} (ht : ∀ i, valuation k (t i : k) = uniformizer k ^ a i)
    {c c' : ℕ} (ha : ∀ i j, j < i → c' + a j ≤ c + a i) {y : GL (Fin n) k} (hy : y ∈ (glData k n).Nm c) :
    diagT k (Fin n) t * y * (diagT k (Fin n) t)⁻¹ ∈ (glData k n).Nm c' :=
  ⟨conj_low t hy.1, mem_Kc.2 (conj_Kc hy.1 (mem_Kc.1 hy.2) t a ht fun i j =>
    (le_or_gt i j).imp (fun h _ hx => low_sub_one hx h) fun h => by have := ha i j h; push_cast; omega)⟩
end UpperTheory.V.Hi.GlAx
