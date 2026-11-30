-- Prove2me | Theorems.hex_17.hex_f7.Thm_ExactVacuumAtlas_Release01_R1_standard_ingoingEF
-- name    : ExactVacuumAtlas.Release01.R1_standard_ingoingEF
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-13T10:34:57.243234+00:00
-- url     : https://prove2.me/theorems/17f7249d-535a-4d60-b818-cf30b4945511
-- title:
--   R1: standard Schwarzschild to ingoing Eddington–Finkelstein coordinates, all real $M$
-- statement:
--   Let $M$ be an arbitrary real number. With $g^{\rm std}_M$ the **standard Schwarzschild metric** $g^{\rm std}_M$ (bundle `Atlas_Schwarzschild_Defs`, coordinates $(t,r,\theta,\varphi)$): $g_{tt}=-(1-2M/r)$, $g_{rr}=1/(1-2M/r)$, $g_{\theta\theta}=r^2$, $g_{\varphi\varphi}=r^2\sin^2\theta$, other entries $0$, with candidate inverse $\hat g^{tt}=-1/(1-2M/r)$, $\hat g^{rr}=1-2M/r$, $\hat g^{\theta\theta}=1/r^2$, $\hat g^{\varphi\varphi}=1/(r^2\sin^2\theta)$, $g^{\rm EF}_{M,1}$ the **Eddington–Finkelstein family** $g^{\rm EF}_{M,\varepsilon}$ (bundle `Atlas_Schwarzschild_Defs`, coordinates $(w,r,\theta,\varphi)$ with $w=v$ for $\varepsilon=1$ ingoing and $w=u$ for $\varepsilon=-1$ outgoing): $g_{ww}=-(1-2M/r)$, $g_{wr}=g_{rw}=\varepsilon$, $g_{\theta\theta}=r^2$, $g_{\varphi\varphi}=r^2\sin^2\theta$, other entries $0$, with candidate inverse $\hat g^{wr}=\hat g^{rw}=\varepsilon$, $\hat g^{rr}=1-2M/r$, $\hat g^{\theta\theta}=1/r^2$, $\hat g^{\varphi\varphi}=1/(r^2\sin^2\theta)$, other entries $0$ at $\varepsilon=1$, the map $\Phi(t,r,\theta,\varphi)=\big(t+r+2M\log\lvert r-2M\rvert,\ r,\ \theta,\ \varphi\big)$, its inverse $\Psi(v,r,\theta,\varphi)=\big(v-r-2M\log\lvert r-2M\rvert,\ r,\ \theta,\ \varphi\big)$, the Jacobian $J$ with $J_{01}=1+\frac{2M}{r-2M}$, $J_{ii}=1$ and all other entries $0$, and the overlap $U^{\rm std}_M=\{x:\ r>0,\ r\neq2M,\ 0<\theta<\pi\}$ ($t,\varphi$ arbitrary; for $M>0$ this has an exterior and an interior component): $$\mathrm{CoordRelation}\big(g^{\rm std}_M,\ g^{\rm EF}_{M,1},\ U^{\rm std}_M,\ U^{\rm std}_M,\ \Phi,\ \Psi,\ J\big).$$ $\mathrm{CoordRelation}(g_1,g_2,U,V,\Phi,\Psi,J)$ (bundle `Atlas_Core_Relation`) asserts: $\Psi(\Phi(x))=x$ for $x\in U$; $\Phi(\Psi(y))=y$ for $y\in V$; $\Phi$ maps $U$ bijectively onto $V$; $\Phi$ is $C^\infty$ on $U$ and $\Psi$ is $C^\infty$ on $V$; for every $x\in U$ and all indices $k,i$ the slice $u\mapsto\Phi(x[x_i:=u])_k$ has derivative $J(x)_{ki}$ at $u=x_i$ (a genuine derivative, not a default value); and $J(x)^{\mathsf T}\,g_2(\Phi(x))\,J(x)=g_1(x)$ for all $x\in U$.
--
--   Relation R1 of the atlas: the explicit change of coordinates between rows 3 and 4 on the whole standard domain (exterior and, for $M>0$, interior). Statements at $r=2M$ are not derived from this relation but from the direct EF certificate on the larger domain.
--
--   **Formalization Note** Everything is coordinate-level on $\mathbb R^4$ (points are functions $\{0,1,2,3\}\to\mathbb R$): no manifold, chart gluing, periodicity of $\varphi$, horizon, causal or global statement is made. Partial derivatives are Mathlib's `deriv` of coordinate slices; the certificates' $C^\infty$ obligations make every derivative used a genuine derivative. Units $G=c=1$, signature $(-,+,+,+)$.
--
--   **Formalization Note (logarithm).** $\log\lvert r-2M\rvert$ stands for Mathlib's `Real.log (r - 2M)`, which equals $\log\lvert r-2M\rvert$ for every $r\neq2M$ (`Real.log_abs`); the Lean expression is unchanged and the domain is not restricted to $r>2M$.
-- source:
--   Müller–Grave catalogue eq. eddFinkel: ds² = −(1−r_s/r) dv² + 2 dv dr + r² dΩ², v = t + r + r_s ln(r − r_s); outgoing form with u = t − r − r_s ln|r − r_s|; Müller–Grave catalogue eq. schwarzschildSpherical (r_s = 2M, G = c = 1); Lean source: repository ExactVacuumAtlas (private repository, not publicly accessible; GitHub remote pending (no GitHub identity on the build server)), commit 35f26e6a22f5d72380094fa94edc72dea667df53, Atlas/Release01.lean#L87-L98 (module Atlas.Release01, file sha256 35a31e5ed932c61f239b2a15b3a2a9d8b3ba78368b5b471af95b0ec0e8e73c30; uploaded stub = platform_mirror/Theorems/Thm_ExactVacuumAtlas_Release01_R1_standard_ingoingEF.lean)

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_a8.hex_1f.Def_Atlas_Core_Relation
import Definitions.hex_f1.hex_29.Def_Atlas_Kerr_Domain
import Definitions.hex_de.hex_29.Def_Atlas_Kerr_Frame
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_e0.hex_41.Def_Atlas_Kerr_InDefs
import Definitions.hex_cc.hex_59.Def_Atlas_Kerr_InParts
import Definitions.hex_1f.hex_6f.Def_Atlas_Kerr_R3
import Definitions.hex_35.hex_c5.Def_Atlas_Minkowski_Cartesian
import Definitions.hex_6b.hex_74.Def_Atlas_Minkowski_R4
import Definitions.hex_44.hex_22.Def_Atlas_Minkowski_Spherical
import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Definitions.hex_bf.hex_a9.Def_Atlas_Schwarzschild_Domain
import Definitions.hex_a5.hex_df.Def_Atlas_Schwarzschild_EFCertParts
import Definitions.hex_32.hex_3f.Def_Atlas_Schwarzschild_EFRelation
import Definitions.hex_49.hex_c8.Def_Atlas_Schwarzschild_StdParts
import Definitions.hex_bb.hex_ec.Def_KerrBL_CoordGeometry
import Definitions.hex_8b.hex_21.Def_KerrBL_Kerr_Metric
open scoped ContDiff

theorem ExactVacuumAtlas.Release01.R1_standard_ingoingEF (M : ℝ) :
    CoordRelation (Schwarzschild.gStd M) (Schwarzschild.gEF M 1)
      (Schwarzschild.domStd M) (Schwarzschild.domStd M)
      (Schwarzschild.toEF M 1) (Schwarzschild.fromEF M 1) (Schwarzschild.EFRelation.jac M 1) := by sorry
