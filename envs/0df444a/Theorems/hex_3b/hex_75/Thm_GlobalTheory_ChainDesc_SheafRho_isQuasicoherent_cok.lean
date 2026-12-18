-- Prove2me | Theorems.hex_3b.hex_75.Thm_GlobalTheory_ChainDesc_SheafRho_isQuasicoherent_cok
-- name    : GlobalTheory.ChainDesc.SheafRho.isQuasicoherent_cok
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:41:47.165497+00:00
-- url     : https://prove2.me/theorems/3b75c3eb-de8f-5072-a9d1-4031cfb0a812
-- title:
--   Sheaf Rho: is Quasicoherent cok
-- statement:
--   The Sheaf Rho construction uses the is Quasicoherent cok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueLieDifferentials.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueLieDifferentials.lean#L39-L41

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_f6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfBasis
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueLieDifferentials
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
noncomputable section
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.SheafRho
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {p h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)} {M : Λ →+* Matrix (Fin h) (Fin h) ℤ}
  {E : B.X.Modules} {ι : E ⟶ freeModule B.X (Fin h)} {Q : AM B Λ} {t : E ⟶ Q.V}

theorem GlobalTheory.ChainDesc.SheafRho.isQuasicoherent_cok [Lie.V.IsQuasicoherent] [Q.V.IsQuasicoherent] (j : Lie ⟶ Q) :
    (cokernel j).V.IsQuasicoherent := by sorry
