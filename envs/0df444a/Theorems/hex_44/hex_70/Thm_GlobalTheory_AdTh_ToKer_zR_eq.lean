-- Prove2me | Theorems.hex_44.hex_70.Thm_GlobalTheory_AdTh_ToKer_zR_eq
-- name    : GlobalTheory.AdTh.ToKer.zR_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:47:24.887652+00:00
-- url     : https://prove2.me/theorems/4470b240-79d4-51d3-bfdf-95b90a9acb35
-- title:
--   To Ker: z R eq
-- statement:
--   The To Ker construction uses the z R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalFrameReadingEqConjugateDatumTheta.lean#L352-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalFrameReadingEqConjugateDatumTheta.lean#L352-L367

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemImageConjugate
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_45.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalFrameReadingEqConjugateDatumTheta
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.ToKer
open GlobalTheory.Ker.ConjDatum
variable {D : D7} {V W : HSp D} {X : Data D.host.E W.rank}
variable (t : D.what₂.Tau ≃ X.Ψ) (ht : ∀ ρ, (t ρ).1 = tauE D ρ)
include ht
variable (C : GlobalTheory.Ker.Ctx V W) (hM : IsMod W rfl X) (hq : X.p0 + C.X.p0 = W.rank)
  {x : Frame X.Ψ W.rank} (hx : IsONFr X x) {B : C.Bas}
  (hB : ∀ ρ, B ρ = (mat x (t ρ)).submatrix id (blockPerm hq))
include hM hx hB
variable (idx : Fin C.g ≃ X.Ψ × Fin W.rank)
  (hi : ∀ j, C.idx j = (C.m.e (t.symm (idx j).1), (blockPerm hq).symm (idx j).2))
include hi

theorem GlobalTheory.AdTh.ToKer.zR_eq {n : ℕ} (u : X.Ψ → Fin n → Fin W.rank → ℂ) (v : GlobalTheory.Ker.WR C.X n)
    (hv : ∀ ρ k a, v (C.m.e ρ) k a = conj (u (t ρ) k a)) (k : Fin n) (j : Fin C.g) :
    GlobalTheory.Ker.zR C.X C.idx (C.xB B) v k j = perC X x (fun τ => u τ k) (idx j) := by sorry
