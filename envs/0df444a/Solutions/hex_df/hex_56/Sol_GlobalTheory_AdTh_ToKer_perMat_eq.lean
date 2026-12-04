-- Prove2me | solution 1 for GlobalTheory.AdTh.ToKer.perMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:17:01.791248+00:00
-- url     : https://prove2.me/submissions/568cfaa1-d995-44ee-bd01-9d1678da80e0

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
import Theorems.hex_75.hex_24.Thm_GlobalTheory_AdTh_ToKer_pv_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
variable (bas : (Fin C.g ⊕ Fin C.g → ℤ) ≃ₗ[ℤ] X.Λ) (hb : ∀ a, (C.bas a : Fin W.rank → D.host.E) = bas a)
include hb
namespace GlobalTheory.AdTh.ToKer
theorem _root_.solution (s : Fin C.g → Fin C.g ⊕ Fin C.g) : perMat C.X C.bas C.idx s (C.xB B) = perMat X bas idx s x := by
  ext i k
  rw [perMat_apply, perMat_apply, hb]
  exact congrFun (pv_eq t ht C hM hq hx hB idx hi _) i
end GlobalTheory.AdTh.ToKer
