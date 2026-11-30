-- Prove2me | Theorems.hex_46.hex_49.Thm_P2M_Formalism_L2_Pj_QAt_FinKey_bind__scale_monomial_89c20ccdf8da
-- name    : P2M_Formalism_L2_Pj_QAt_FinKey_bind__scale_monomial_89c20ccdf8da
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:25.824854+00:00
-- url     : https://prove2.me/theorems/4649d960-194b-5d79-8aed-0168f4125a21
-- title:
--   P2 M Formalism L2 Pj QAt Fin Key bind  scale monomial 89c20ccdf8da: P2 M Formalism L2 Pj QAt Fin Key bind  scale monomial 89c20ccdf8da
-- statement:
--   The P2 M Formalism L2 Pj QAt Fin Key bind  scale monomial 89c20ccdf8da construction uses the P2 M Formalism L2 Pj QAt Fin Key bind  scale monomial 89c20ccdf8da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/FinKey.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/FinKey.lean#L11-L15

import Definitions.hex_4b.hex_e2.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_FinAtOfStatement
import Definitions.hex_78.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_FinKey
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FreeQuotientRank MvPolynomial
open Formalism.L2.Pj.QAt.FinKey

theorem P2M_Formalism_L2_Pj_QAt_FinKey_bind__scale_monomial_89c20ccdf8da {ι R : Type} [CommRing R] (a : ι → R) (ν : ι →₀ ℕ) (r : R) :
    bind₁ (fun x => C (a x) * X x) (monomial ν r) = monomial ν (r * ν.prod fun x e => a x ^ e) := by sorry

alias «Formalism».«L2».«Pj».«QAt».«FinKey».«bind₁_scale_monomial» := P2M_Formalism_L2_Pj_QAt_FinKey_bind__scale_monomial_89c20ccdf8da
