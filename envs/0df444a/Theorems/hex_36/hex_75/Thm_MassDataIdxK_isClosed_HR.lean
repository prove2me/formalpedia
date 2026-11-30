-- Prove2me | Theorems.hex_36.hex_75.Thm_MassDataIdxK_isClosed_HR
-- name    : MassDataIdxK.isClosed_HR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:52:58.38362+00:00
-- url     : https://prove2.me/theorems/36751a7c-a8ad-51ee-abfc-2694cc7b35bf
-- title:
--   Mass Data Idx K: is Closed HR
-- statement:
--   The Mass Data Idx K construction uses the is Closed HR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/IsOpenForallMulVec.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/IsOpenForallMulVec.lean#L110-L119

import Mathlib
import Definitions.hex_5f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatOpenCompact
import Definitions.hex_9a.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_IsOpenForallMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxK
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

theorem MassDataIdxK.isClosed_HR (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) :
    IsClosed ((HR (Fv F v) σ J : Subgroup (GL (Fin n) (Fv F v ⊗[F] E))) : Set (GL (Fin n) (Fv F v ⊗[F] E))) := by sorry
