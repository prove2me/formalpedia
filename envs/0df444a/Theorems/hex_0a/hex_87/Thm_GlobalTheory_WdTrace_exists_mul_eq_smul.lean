-- Prove2me | Theorems.hex_0a.hex_87.Thm_GlobalTheory_WdTrace_exists_mul_eq_smul
-- name    : GlobalTheory.WdTrace.exists_mul_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:20:32.364148+00:00
-- url     : https://prove2.me/theorems/0a87367e-5b75-5b5f-85a0-83d7b8a9298b
-- title:
--   Wd Trace: exists mul eq smul
-- statement:
--   The Wd Trace construction uses the exists mul eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilTraceEqOfSameWd.lean#L35-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilTraceEqOfSameWd.lean#L35-L88

import Mathlib
import Definitions.hex_a2.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__LocalGlobalAboveL_e35a00980d07d265
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceRMulPowEqZero
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WdTrace
open Polynomial IsNilpotent
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.WdTrace.exists_mul_eq_smul {t : Ine (F := E) A →* Multiplicative ℤ_[l]} (ht : IsTameChar t)
    {r : G E Ω →* GL n (Qbar l)} {N : Matrix n n (Qbar l)} (hN : IsMonodromy t r N)
    (g : Weil h) : ∃ d : Qbar l,
      N * (r (g : G E Ω) : Matrix n n (Qbar l)) = d • ((r (g : G E Ω) : Matrix n n (Qbar l)) * N) := by sorry
