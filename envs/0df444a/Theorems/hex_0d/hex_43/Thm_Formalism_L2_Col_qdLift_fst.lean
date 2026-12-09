-- Prove2me | Theorems.hex_0d.hex_43.Thm_Formalism_L2_Col_qdLift_fst
-- name    : Formalism.L2.Col.qdLift_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T17:58:35.446307+00:00
-- url     : https://prove2.me/theorems/0d4339e0-7d5b-5243-a6ab-507aff8ae9fd
-- title:
--   Col: qd Lift fst
-- statement:
--   The Col construction uses the qd Lift fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLift.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLift.lean#L60-L66

import Definitions.hex_41.hex_14.Def_Formalism_LocalToGlobal_Columns_TwQSurj
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_d9.hex_3d.Def_Formalism_LocalToGlobal_Columns_TwQLift
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}

theorem Formalism.L2.Col.qdLift_fst (q : QLoc hc n Q Θ) (P : Q) (k : GL (Fin n) ((qv F P.1).adicCompletion F)) :
    bc ((RingHom.fst _ _).comp (q.sp P).toRingHom) (qdLift q P k) = k := by sorry
