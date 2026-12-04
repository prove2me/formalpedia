-- Prove2me | solution 1 for Formalism.L2.Ker.kerStdLatOn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:56:32.43102+00:00
-- url     : https://prove2.me/submissions/123a34c3-8cb2-46e2-ae42-22880d112e5a

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_cc.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_EmbCInjective
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_fe.hex_54.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IntCurveOfScale
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
import Definitions.hex_58.hex_41.Def_Formalism_LocalToGlobal_AlgebraicTheory_LocNormScale
import Definitions.hex_7d.hex_80.Def_Formalism_LocalToGlobal_AlgebraicTheory_SplitPlaceScaledBound
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Definitions.hex_44.hex_2d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms
import Theorems.hex_a8.hex_db.Thm_Formalism_L2_Ker_kerStd_core
import Theorems.hex_67.hex_10.Thm_Formalism_L2_Ker_kerStd_congr
import Theorems.hex_5c.hex_73.Thm_Formalism_L2_Ker_KS_ambOf_cmBase
import Theorems.hex_57.hex_6e.Thm_Formalism_L2_Ker_KS_cmBase_isCm
import Theorems.hex_14.hex_d5.Thm_Formalism_L2_Ker_KS_intCurve_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.AlgTh (KerStd)
namespace Formalism.L2.Ker
theorem _root_.solution (Q : D7 → ℕ → Prop) (hK : ∀ D, KappaOn Q D) : KerStdLatOn Q := by
  intro D X s cc δ B χ cD a b N N' a₀ b₀ c₀ ha hd lam hlam p _ ι hok hcc hδ hχ hcm hl hae hbe hN hN' hsN hsN' hdisc hcD hp hQ
  refine kerStd_congr (KS.ambOf_cmBase B a₀ b₀ c₀ ha hd lam hlam s hcm hl χ cD) N N' a₀ b₀ c₀ ha hd hd lam hlam p ι ?_
  exact kerStd_core s (KS.cmBase B a₀ b₀ c₀ ha hd lam hlam hcm hl) χ cD N N' a₀ b₀ c₀ ha hd lam hlam p ι hok hcc hδ hχ hcm
    (KS.cmBase_isCm B a₀ b₀ c₀ ha hd lam hlam hcm hl) hae hbe hN hN' hsN hsN' hdisc hcD
    (KS.intCurve_base (KS.cmBase B a₀ b₀ c₀ ha hd lam hlam hcm hl) hcc hδ p hp ι)
    (hK D cc δ _ hcc hδ p ι hQ)
end Formalism.L2.Ker
