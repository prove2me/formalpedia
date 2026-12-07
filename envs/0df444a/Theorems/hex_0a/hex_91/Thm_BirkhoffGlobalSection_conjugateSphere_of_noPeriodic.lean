-- Prove2me | Theorems.hex_0a.hex_91.Thm_BirkhoffGlobalSection_conjugateSphere_of_noPeriodic
-- name    : BirkhoffGlobalSection.conjugateSphere_of_noPeriodic
-- status  : Proved
-- author  : @arleee
-- created : 2026-12-07T06:53:10.656281+00:00
-- url     : https://prove2.me/theorems/0a91df5d-a4d5-5212-8d72-6daf96cdf7dd
-- title:
--   Positive elliptic rational disk boundaries lie on admissible spheres
-- statement:
--   Assume that no positive elliptic rational disk in the standard contact sphere $(S^3,\xi_0)$ has a nonconstant periodic characteristic orbit in its punctured interior. Let $K\subset S^3$ bound a positive elliptic rational disk $D$: a smooth embedded disk whose boundary parametrization realizes exactly the antipodal coincidences, whose boundary is positively transverse to $\xi_0$, and whose characteristic foliation has a single singular point, positive elliptic in the prescribed linear normal form. Then $K$ is the image of the standard circle on an admissible sphere: there are admissible sphere data $(f,N)$ with
--   $$f(K_0)=K .$$
--
--   Here $K_0=S^3\cap\{y_1=y_3=0\}$ is the equator of the standard sphere $S_0=S^3\cap\{y_3=0\}$. Admissible data $(f,N)$ consist of an odd smooth embedding $f$ of $S_0$ into $S^3$ and a transverse field $N$ along it, such that the tubular map has positive Jacobian along $S_0$ and the contact form pulls back, on tangent vectors and on $N$, to a smooth, even, positive multiple of the standard one (see the definition `BirkhoffGlobalSection_AdmissibleSphere`).
--
--   The sphere is the doubled disk $D\cup(-D)$, rounded along $K$, reparametrized so that its characteristic foliation matches that of $S_0$. The hypothesis on periodic orbits holds in $(S^3,\xi_0)$ by Bennequin's theorem. Together with an extension theorem for admissible sphere germs, this statement gives the classification of the knots $K$ up to equivariant contactomorphism.
--
--   **Formalization Note** The hypothesis is `DiskDyn.NoPeriodic D.disk` for every positive elliptic rational disk; the conclusion is `TopLevel.ConjugateSphere K`.
-- source:
--   Baker–Etnyre, Rational linking and contact geometry, https://etnyre.math.gatech.edu/preprints/papers/ratlink.pdf, Lemma 1.1 (p. 4) and the proof of Theorem 5.1 (pp. 10–13), specialized to p = 2: the characteristic foliation of the rational disk and the standard model sphere

import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere
open scoped ContDiff

namespace BirkhoffGlobalSection

theorem conjugateSphere_of_noPeriodic
    (hnp : ∀ (K : Set Phase) (D : PositiveEllipticRationalDisk K), DiskDyn.NoPeriodic D.disk)
    (K : Set Phase) (D : PositiveEllipticRationalDisk K) : TopLevel.ConjugateSphere K := by
  sorry

end BirkhoffGlobalSection
