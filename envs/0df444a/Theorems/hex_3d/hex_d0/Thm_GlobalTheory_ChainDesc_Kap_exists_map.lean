-- Prove2me | Theorems.hex_3d.hex_d0.Thm_GlobalTheory_ChainDesc_Kap_exists_map
-- name    : GlobalTheory.ChainDesc.Kap.exists_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:28:01.446714+00:00
-- url     : https://prove2.me/theorems/3dd04a52-cde4-5c64-ad15-30393970f2d8
-- title:
--   Kap: exists map
-- statement:
--   The Kap construction uses the exists map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPUnique.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPUnique.lean#L54-L67

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCoverStatement
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_0c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPUnique
import Theorems.hex_eb.hex_2e.Thm_GlobalTheory_AmpleCrit_exists_map
import Theorems.hex_e9.hex_50.Thm_GlobalTheory_ArcSeries_exists_map
import Theorems.hex_ea.hex_db.Thm_GlobalTheory_ConjPermutes_exists_map
import Theorems.hex_08.hex_f0.Thm_GlobalTheory_Ex_TorsMatch_exists_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_TripleGlue_DensePart_exists_map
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
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.Kap
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O} {Λ : Type} [CommRing Λ]
variable {p h o : ℕ} [Fact p.Prime] {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)}

theorem GlobalTheory.ChainDesc.Kap.exists_map [Lie.V.IsQuasicoherent] {n : ℕ} (hn : n < o) [Mono (ι n)] {Q : AM B Λ} {t : E n ⟶ Q.V}
    (k : IsQuot M (ι n) (latOf (ι (n + 1))) Q t) {W : B.X.Opens} (hW : IsAffineOpen W)
    (D : ChainOn p h o Lie Om π γ W) (hD : Fits ι D) :
    ∃ ψ : Γ(Q.V, W) →+ Γ((cokernel (smulA Lie (p : Γ(B.X, ⊤)))).V, W), IsFrobLin Γ(B.X, W) p (p ^ (n + 1)) ψ ∧
      ∀ (s : Γ(E n, W)) (x : D.L n) (y : Γ(Lie.V, W)), x.1 = crd (ι n) W s →
        D.κ n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y →
          ψ (t.app W s) = (cokernel.π (smulA Lie (p : Γ(B.X, ⊤)))).hom.app W y := by sorry
