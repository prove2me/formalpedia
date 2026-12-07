-- Prove2me | Theorems.hex_08.hex_83.Thm_UpperTheory_V_Ws_sp4Of
-- name    : UpperTheory.V.Ws.sp4Of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:06.514671+00:00
-- url     : https://prove2.me/theorems/08835459-c6d5-5ff7-ae7f-1be8a321d988
-- title:
--   Ws: sp4 Of
-- statement:
--   The Ws construction uses the sp4 Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/CharpolyMapRep.lean#L47-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/CharpolyMapRep.lean#L47-L78

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_72.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_PtOver
import Definitions.hex_d2.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_PtPair
import Definitions.hex_37.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_CobOfCoord
import Definitions.hex_ce.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_BlockPart
import Definitions.hex_67.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_NotOver
import Definitions.hex_77.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_DiagConst
import Definitions.hex_1a.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_IsDvrCoef
import Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_NePure
import Definitions.hex_83.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AmbZero
import Definitions.hex_3a.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_CharpolyMapRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.sp4Of :
    CohomologyHyp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ ι : PadicAlgCl l ≃+* ℂ, Con D → Pur D ι → Autm D ι → D.Fin0 ∧ D.NoEnd ∧ D.AllIrr (UpperTheory.V.Aut.IsAut4 ι) := by sorry
