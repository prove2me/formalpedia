-- Prove2me | Theorems.hex_22.hex_0c.Thm_WeilConjectures_PoincareDuality_TraceFK_chartCurveTrace_supported
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_supported
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:31.446403+00:00
-- url     : https://prove2.me/theorems/220c87f6-9d4e-513a-89b0-e9c0155b9160
-- title:
--   The trace of curves with supports, compatibly with transfer
-- statement:
--   For an open $U\subset P$ and a finite flat $p:P\to Y$ of smooth proper curves, the transfer on $H^2(P,j_!p^*\mathbb Z/n)$ is compatible with the identifications with $\mathbb Z/n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Mathlib

open WeilConjectures
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_supported {k : Type} [Field k] [IsAlgClosed k]
    {U P Y : Scheme.{0}} [IsIntegral P] [IsIntegral Y]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [IsDominant p] [IsLocallyNoetherian Y]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (hp : p ≫ cY = cP) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj (constZN Y n))).H 2) :
    let A := ZN n
    let G := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))
    let a := (forgetSupport j p).app (const Y A)
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map (phi cY n hζ) 2
        (Sheaf.H.map ((supportedTrace j p).app (const Y A)) 2 ((HFiniteEquiv p G 2).symm z))) =
      HigherDirectImage.Curve.H2muEquivZMod cP n hn
        (Sheaf.H.map (phi cP n hζ) 2 (Sheaf.H.map (a ≫ (constIso p A).hom) 2 z)) := by sorry
