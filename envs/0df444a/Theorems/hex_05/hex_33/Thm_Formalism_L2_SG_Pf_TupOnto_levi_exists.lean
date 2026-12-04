-- Prove2me | Theorems.hex_05.hex_33.Thm_Formalism_L2_SG_Pf_TupOnto_levi_exists
-- name    : Formalism.L2.SG.Pf.TupOnto.levi_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:53:45.878492+00:00
-- url     : https://prove2.me/theorems/05333e15-51ca-5ec6-99e3-8eac733b6e41
-- title:
--   Tup Onto: levi exists
-- statement:
--   The Tup Onto construction uses the levi exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L126-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L126-L147

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  (e f : Fin r → S.V) (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hee hff hef

theorem Formalism.L2.SG.Pf.TupOnto.levi_exists (U : Matrix (Fin r) (Fin r) E) (hdet : U.det = 1) :
    ∃ ν : S.V ≃ₗ[E] S.V, (∀ x y, S.hT (ν x) (ν y) = S.hT x y) ∧ (∀ j, ν (e j) = ∑ c, U c j • e c) ∧
      (∀ j, ν (f j) = ∑ c, (U.conjTranspose)⁻¹ c j • f c) ∧
      (∀ v, (∀ a, S.hT (f a) v = 0) → (∀ a, S.hT (e a) v = 0) → ν v = v) ∧
      (∀ v, (∀ a, S.hT (e a) v = 0) → ν v - v ∈ Submodule.span E (Set.range e)) := by sorry
