-- Prove2me | Theorems.hex_1f.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_stepLevel0_mem
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.stepLevel0_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:09:53.488923+00:00
-- url     : https://prove2.me/theorems/1fbe8934-3aa7-575e-bd53-8b16c76ff840
-- title:
--   Fr: step Level0 mem
-- statement:
--   The Fr construction uses the step Level0 mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrLoc.lean#L185-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrLoc.lean#L185-L211

import Definitions.hex_7e.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrCore
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
open Formalism.L2.Herm

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.stepLevel0_mem {hc : CMData F E} {S : HSpace E} {gp : Fin 2 → ℕ} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    (hsd : dualL hc S Lb = Lb) (lev : StepLevel0 hc S gp Lb) (T : ℕ) (k : GL (Fin S.rank) 𝒜) (hkU : k ∈ UAf hc S)
    (hst : ∀ u, u ∈ hat F Lb ↔ (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u ∈ hat F Lb)
    (hcg : ∀ u ∈ hat F (dualL hc S Lb), ∃ z ∈ hat F (dualL hc S Lb),
      (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u - u = ((T * gp 0 * gp 1 : ℕ) : 𝒜) • z) :
    k ∈ lev.U := by sorry
