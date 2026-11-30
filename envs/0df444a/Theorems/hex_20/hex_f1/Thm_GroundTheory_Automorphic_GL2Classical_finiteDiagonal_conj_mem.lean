-- Prove2me | Theorems.hex_20.hex_f1.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_conj_mem
-- name    : GroundTheory.Automorphic.GL2Classical.finiteDiagonal_conj_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:55.61961+00:00
-- url     : https://prove2.me/theorems/20f16694-fb72-5232-b64f-de5c066aae49
-- title:
--   GL2 Classical: finite Diagonal conj mem
-- statement:
--   The GL2 Classical construction uses the finite Diagonal conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L341-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L341-L352

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.finiteDiagonal_conj_mem {w : FiniteAdelicGL ℚ 2} {M : ℕ}
    (hconj : ∀ y ∈ levelIdeal M, w⁻¹ * unipFin y * w ∈ Gamma0Level N) {γ : GL (Fin 2) ℚ}
    {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) (hw : w = finiteDiagonal ℚ 2 γ * u) {q : ℚ}
    (hq : algebraMap ℚ 𝔸f q ∈ levelIdeal M) :
    finiteDiagonal ℚ 2 (γ⁻¹ * unipRat q * γ) ∈ Gamma0Level N := by sorry
